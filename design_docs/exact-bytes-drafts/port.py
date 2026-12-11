import re,sys
def split_items(s):
    items=[];cur='';depth=0
    for ch in s:
        if ch=='[': depth+=1
        if ch==']': depth-=1
        if ch.isspace() and depth==0:
            if cur: items.append(cur); cur=''
        else: cur+=ch
    if cur: items.append(cur)
    return items
def port_call(t, pos, extra=' None tπh', proof='done', nitems=7):
    """t: file text; pos: index of 'iMod ("Cl" $!' occurrence. returns new text."""
    w=t.index(' with "',pos)
    t=t[:w]+extra+t[w:]
    w=t.index(' with "',pos)+7
    e=t.index('"',w)
    items=split_items(t[w:e])
    g=sum(1 for it in items[:nitems] if it in ('[%]','[]') or (it.startswith('[') and it not in ('[//]',) and not it.startswith('[$')))
    items.insert(nitems,'[%]')
    t=t[:w]+' '.join(items)+t[e:]
    # find end of the iMod statement: first '.\n' after the 'as' part at depth 0
    k=t.index(' as ',e)
    # skip to end of statement
    depth=0;i=k
    while True:
        ch=t[i]
        if ch in '([{': depth+=1
        elif ch in ')]}': depth-=1
        elif ch=='.' and depth==0 and t[i+1] in '\n ': break
        i+=1
    i+=1
    # now parse brace blocks
    cnt=0
    while cnt<g:
        j=t.index('{',i)
        assert t[i:j].strip()=='' , repr(t[i:j])
        depth=0;m=j
        while True:
            if t[m]=='{': depth+=1
            elif t[m]=='}':
                depth-=1
                if depth==0: break
            m+=1
        i=m+1; cnt+=1
    # indentation of next line
    nl=t.index('\n',i) if cnt>0 else i
    # determine indentation from following block
    j=t.index('{',i) if '{' in t[i:i+400] else None
    line_start=t.rfind('\n',0,j)+1
    ind=t[line_start:j]
    ins='\n'+ind+'{ '+proof+'. }'
    t=t[:i]+ins+t[i:]
    return t
