#!/usr/bin/env python3
"""Unused internal items of src/lambda_verus/typing: not reachable from the interface report (design_docs/interface.md), the instances, the examples and *_tests.v files, the Hint/Ltac/Notation lines and the files outside typing (the generic library files LIB excluded). Usage: python3 tools/unused_items.py [--delete]"""
import re, os, sys, glob
ROOT=os.environ.get('VBROOT',os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TYP=ROOT+'/src/lambda_verus/typing'
LIB={'atomic_inv','local_inv','fixpoint','ghost','type','minirust_ops','uniq_cmra','ra','protocol',
     'protocol_borrow','proph_protocol','gsp_laws','gsp_protocol','gsp_typing','gsp_uniq','gmb_cells','gmb_uniq'}
KW=r'(?:Lemma|Theorem|Corollary|Fact|Remark|Proposition|Definition|Fixpoint|CoFixpoint|Inductive|Record|Structure|Class|Instance|Let|Program Definition|Program Fixpoint|Program Instance|Canonical Structure|Canonical)'
START=re.compile(r'^\s*(?:#\[[^\]]*\]\s*)?(?:(?:Local|Global|Polymorphic|Monomorphic)\s+)*'+KW+r'\s+([A-Za-z_\u0080-￿][\w\'\u0080-￿]*)')
INST=re.compile(r'^\s*(?:#\[[^\]]*\]\s*)?(?:(?:Local|Global)\s+)*(?:Program\s+)?(?:Instance|Canonical)\b')
TOK=re.compile(r"[^\W\d][\w']*")
BRK=re.compile(r'^\s*(?:#\[[^\]]*\]\s*)?(?:(?:Local|Global)\s+)?(?:Section|End|Module|Hint|Ltac|Tactic Notation|Notation|Infix|Arguments|Existing Instance|Existing Instances|Typeclasses|Opaque|Transparent|Implicit|Context|Variable|Variables|Hypothesis|Set|Unset|Require|From|Import|Export|Open|Close|Declare|Coercion|Remove|Create|Add|Generalizable)\b')
def strip_comments(t):
    out=[];depth=0;i=0;n=len(t);instr=False
    while i<n:
        c=t[i]
        if not depth and c=='"': instr=not instr
        if not instr and t.startswith('(*',i): depth+=1;out.append('  ');i+=2;continue
        if not instr and depth and t.startswith('*)',i): depth-=1;out.append('  ');i+=2;continue
        out.append(('\n' if c=='\n' else ' ') if depth else c); i+=1
    return ''.join(out)
def analyse():
    files=glob.glob(ROOT+'/src/lambda_verus/**/*.v',recursive=True)
    items={}; outside=[]; filedata={}
    for f in files:
        raw=open(f).read(); t=strip_comments(raw); lines=t.split('\n'); rawl=raw.split('\n')
        base=os.path.basename(f)[:-2]
        intyp=os.path.dirname(f)==TYP and not f.endswith('_tests.v') and base not in LIB
        starts=[(i,m.group(1),bool(INST.match(l))) for i,l in enumerate(lines) for m in [START.match(l)] if m]
        covered=[False]*len(lines)
        for k,(i,name,isinst) in enumerate(starts):
            j=starts[k+1][0] if k+1<len(starts) else len(lines)
            e=i+1
            while e<j and not BRK.match(lines[e]): e+=1
            while e>i+1 and lines[e-1].strip()=='': e-=1
            for x in range(i,e): covered[x]=True
            body='\n'.join(lines[i:e])
            items.setdefault(name,[]).append((f,i,e,body,intyp,isinst))
            if not intyp or isinst: outside.append(body)
        outside.append('\n'.join(l for x,l in enumerate(lines) if not covered[x]))
        filedata[f]=(rawl,lines)
    return items,outside,filedata
def unused(excl=()):
    items,outside,filedata=analyse()
    roots=set(TOK.findall(open(ROOT+'/design_docs/interface.md').read()))|set(excl)
    for t in outside: roots|=set(TOK.findall(t))
    reach=set(); stack=[r for r in roots if r in items]
    while stack:
        n=stack.pop()
        if n in reach: continue
        reach.add(n)
        for rec in items[n]:
            for tk in set(TOK.findall(rec[3])):
                if tk in items and tk not in reach: stack.append(tk)
    res=[(rec[0],rec[1],rec[2],n) for n,recs in items.items() if n not in reach for rec in recs if rec[4] and not rec[5]]
    return sorted(res),filedata
if __name__=='__main__':
    excl=[]
    if '--exclude' in sys.argv: excl=sys.argv[sys.argv.index('--exclude')+1].split(',')
    res,filedata=unused(excl)
    tot=sum(e-s for f,s,e,n in res)
    for f,s,e,n in res: print(f"{os.path.relpath(f,TYP)}:{s+1}-{e} {n}")
    print(f"# {len(res)} items, {tot} lines",file=sys.stderr)
    if '--delete' in sys.argv:
        byf={}
        for f,s,e,n in res: byf.setdefault(f,[]).append((s,e))
        for f,rs in byf.items():
            rawl,lines=filedata[f]; kill=set()
            for s,e in rs:
                # the doc comment directly above (not a section header)
                a=s
                while a>0 and lines[a-1].strip()=='' and rawl[a-1].strip()!='': a-=1
                if a<s and not re.match(r'^\s*\(\*\* \*',rawl[a]) and rawl[a].lstrip().startswith('(*'): pass
                else: a=s
                for x in range(a,e): kill.add(x)
            # a blank line closing a deleted block whose line above is blank too
            for s0,e0 in rs:
                pass
            ks=sorted(kill); extra=set()
            for x in ks:
                if x+1 not in kill and x+1 < len(rawl) and rawl[x+1].strip()=='':
                    y=x
                    while y in kill: y-=1
                    if y>=0 and rawl[y].strip()=='': extra.add(x+1)
            kill|=extra
            out=[l for x,l in enumerate(rawl) if x not in kill]
            open(f,'w').write('\n'.join(out))
