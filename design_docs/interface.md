# VerusBelt: public interface

## Contents

- [Language: memory model and semantics](#language-memory-model-and-semantics)
  - [Values, bytes and MiniRust types](#values-bytes-and-minirust-types)
  - [Encoding and decoding](#encoding-and-decoding)
  - [Layouts](#layouts)
  - [Unions](#unions)
  - [Possible bytes](#possible-bytes)
  - [Expressions](#expressions)
  - [Place expressions](#place-expressions)
  - [Operational semantics](#operational-semantics)
  - [Adequacy](#adequacy)
  - [Translation to MiniRust](#translation-to-minirust)
  - [Definitions used by the statements](#definitions-used-by-the-statements)
    - [Integers and bytes](#integers-and-bytes)
    - [Operators](#operators)
    - [Pointers and layouts](#pointers-and-layouts)
    - [Expressions and states](#expressions-and-states)
- [Types](#types)
  - [Judgments](#judgments)
  - [Program rules](#program-rules)
  - [Integers, booleans, unit](#integers-booleans-unit)
  - [MiniRust operators and intrinsics](#minirust-operators-and-intrinsics)
  - [Uninitialized memory](#uninitialized-memory)
  - [Boxes (owned pointers)](#boxes-owned-pointers)
  - [Shared references](#shared-references)
  - [Unique (mutable) borrows](#unique-mutable-borrows)
  - [Structs](#structs)
  - [Enums](#enums)
  - [Unions](#unions-1)
  - [Arrays](#arrays)
  - [Slices](#slices)
  - [Fat pointers](#fat-pointers)
  - [Structs with an unsized tail](#structs-with-an-unsized-tail)
  - [Functions](#functions)
  - [Function pointers](#function-pointers)
  - [Trait objects](#trait-objects)
  - [PCell and its permissions](#pcell-and-its-permissions)
  - [Raw pointers and points-to permissions](#raw-pointers-and-points-to-permissions)
  - [Ghost and tracked values](#ghost-and-tracked-values)
  - [Resource algebras](#resource-algebras)
  - [Storage protocols](#storage-protocols)
  - [Invariants](#invariants)
  - [Type constructors: modification and fixpoints](#type-constructors-modification-and-fixpoints)
  - [Threads](#threads)
  - [Definitions used by the statements](#definitions-used-by-the-statements-1)
    - [Lifetimes and lifetime contexts](#lifetimes-and-lifetime-contexts)
    - [Type contexts, continuation contexts, specifications](#type-contexts-continuation-contexts-specifications)
    - [Syntactic types and their layouts](#syntactic-types-and-their-layouts)
    - [Maps between syntactic types](#maps-between-syntactic-types)
    - [Semantic types](#semantic-types)
    - [Programs](#programs)
    - [Heterogeneous lists](#heterogeneous-lists)
- [Place typing](#place-typing)
  - [Place types and contexts](#place-types-and-contexts)
  - [Place expressions of contexts](#place-expressions-of-contexts)
  - [Side conditions](#side-conditions)
  - [Conversions between types and place types](#conversions-between-types-and-place-types)
  - [Changing a place type](#changing-a-place-type)
  - [Read, move, write, memcpy](#read-move-write-memcpy)
  - [Share and borrow](#share-and-borrow)
  - [Opened places below unique borrows](#opened-places-below-unique-borrows)
  - [Two-phase borrows](#two-phase-borrows)
  - [Unblocking](#unblocking)
  - [Resolve](#resolve)
  - [Basic drops](#basic-drops)
  - [Forget](#forget)
  - [Unfold and fold](#unfold-and-fold)
    - [Boxes, references, structs, arrays, enums](#boxes-references-structs-arrays-enums)
    - [Under a place shared as a whole](#under-a-place-shared-as-a-whole)
    - [Unique borrows of slices](#unique-borrows-of-slices)
    - [Boxes and fat positions in owned places](#boxes-and-fat-positions-in-owned-places)
    - [Structs with an unsized tail](#structs-with-an-unsized-tail-1)
    - [Unions](#unions-2)
  - [Owned slice places (indexing)](#owned-slice-places-indexing)
  - [Shared slice places (indexing)](#shared-slice-places-indexing)
  - [Indexing below a unique borrow of an array](#indexing-below-a-unique-borrow-of-an-array)
  - [Case analysis on enums](#case-analysis-on-enums)
  - [Resolved unique borrows](#resolved-unique-borrows)
  - [Projection rules](#projection-rules)
  - [Drop elaboration](#drop-elaboration)
  - [Definitions used by the statements](#definitions-used-by-the-statements-2)
    - [Place types](#place-types)
    - [Place contexts and programs](#place-contexts-and-programs)
    - [Side conditions and conversions](#side-conditions-and-conversions)
    - [Projections](#projections)
- [Send, Sync, Copy](#send-sync-copy)
  - [Classes](#classes)
  - [Instances](#instances)
- [Soundness](#soundness)
  - [Definitions used by the statements](#definitions-used-by-the-statements-3)
    - [Soundness](#soundness-1)
- [Status](#status)

## Language: memory model and semantics

The language λVerus is defined using standard Iris definition machinery. Semantics of primitive operations are defined by the `head_step` reduction, and more complex operations are written as programs over the core language.

Our definition is based on RustBelt's λRust, which a number of enhancements: notably, we use memory based on "abstract bytes" in place of RustBelt's unbounded words, and we use encoding and decoding procedures to write and read from memory.

We attempt to reflect the Rust semantics as defined by MiniRust, and many of the definitions below link to the relevant MiniRust definition that it's based off of. There are a number of deviations, some documented and some not.

Our concurrency model includes two memory orderings: SC (sequentially consistent) and NA (non-atomic). We don't model Tree Borrows.

### Values, bytes and MiniRust types

**`thin_ptr`** — a location is a block and an address *(lang/minirust.v:70)* [(MiniRust link, pointer.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/pointer.md?plain=1#L31-L34)
```coq
Definition thin_ptr : Set := block * Z.
```

**`no_provenance`** — the reserved block of the pointers without provenance (`addr_ptr a := (no_provenance, a)`), never allocated *(lang/minirust.v:79)* [(MiniRust link, pointer.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/pointer.md?plain=1#L33)
```coq
Definition no_provenance : block := 1%positive.
```

**`provenance_of`** — the provenance of a pointer: none in `no_provenance` *(lang/minirust.v:83)* [(MiniRust link, pointer.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/pointer.md?plain=1#L33)
```coq
Definition provenance_of (l : thin_ptr) : option block := if decide (l.1 = no_provenance) then None else Some l.1.
```

**`provenance_frag`** — a provenance fragment: the block of a pointer and the position of the byte in it *(lang/minirust.v:245)* [(MiniRust link, interface.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/interface.md?plain=1#L23)
```coq
Definition provenance_frag : Set := block * nat.
```

**`AbstractByte`** — a byte in memory: uninitialized, or initialized with an optional provenance fragment *(lang/minirust.v:247)* [(MiniRust link, interface.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/interface.md?plain=1#L28)
```coq
Inductive AbstractByte :=
| Uninit
| Init (b : Z) (p : option provenance_frag).
```

**`Value`** — MiniRust values (the results of typed loads). Also used to represent a MiniRust `Place` (via a tuple). *(lang/minirust.v:273)* [(MiniRust link, values.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/values.md?plain=1#L7)
```coq
Inductive Value : Set :=
| VInt (z : Z)
| VBool (b : bool)
| VPtr (l : thin_ptr)
| VWPtr (l : thin_ptr) (m : ptr_vmeta)
| VTuple (vs : list Value)
| VVariant (tag : Z) (data : Value)
| VUnion (cs : list (list AbstractByte)).
```

**`ptr_vmeta`** — the metadata of a wide pointer value (MiniRust's `PointerMeta`): a length or a thin vtable pointer *(lang/minirust.v:264)*
```coq
Inductive ptr_vmeta : Set :=
| VMLen (n : Z)
| VMVtable (vtable : thin_ptr).
```

**`IntType`** — integer types (size and signedness) *(lang/minirust.v:162)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L94)
```coq
Record IntType := IntTy { int_signed : bool; int_size : nat }.
```

**`mty`** — MiniRust types: the layouts of typed memory accesses *(lang/minirust.v:475)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L21)
```coq
Inductive mty : Set :=
| MInt (it : IntType)
| MBool
| MPtr (pt : ptr_type)
| MTuple (fields : list (nat * mty)) (size align : nat)
| MEnum (variants : list (mty * nat * tagger)) (d : discr) (size align : nat)
| MUnion (fields : list (nat * mty)) (chunks : list (nat * nat)) (size align : nat).
```

**`ptr_type`** — MiniRust's `PtrType`: references, boxes (safe pointers, with the information of their pointee), raw pointers, function pointers, stand-alone vtable pointers *(lang/minirust.v:449)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L35)
```coq
Inductive ptr_type :=
| PTRef (mutbl : mutability) (pointee : pointee_info)
| PTBox (pointee : pointee_info)
| PTRaw (k : meta_kind)
| PTFnPtr
| PTVTablePtr.
```

**`mutability`** — the mutability of a reference *(lang/minirust.v:432)* [(libspecr link, mutability.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/mutability.rs?plain=1#L7-L12)
```coq
Inductive mutability := Immutable | Mutable.
```

**`pointee_info`** — MiniRust's `PointeeInfo` without `unsafe_cells`, `unpin`: the layout strategy of the pointee, whether it is inhabited and whether it is `Freeze` *(lang/minirust.v:440)*
```coq
Record pointee_info :=
  PointeeInfo { pi_layout : lay_strategy; pi_inhabited : bool; pi_freeze : bool }.
```

**`pt_kind`** — the metadata kind of a pointer type *(lang/minirust.v:460)*
```coq
Definition pt_kind (pt : ptr_type) : meta_kind :=
  match pt with
  | PTRef _ pi | PTBox pi => ls_kind pi.(pi_layout)
  | PTRaw k => k
  | PTFnPtr | PTVTablePtr => MKThin
  end.
```

**`ls_kind`** — the metadata kind of a layout strategy *(lang/minirust.v:423)*
```coq
Fixpoint ls_kind (ls : lay_strategy) : meta_kind :=
  match ls with
  | LSSized _ _ => MKThin
  | LSSlice _ _ => MKLen
  | LSDyn => MKVtable
  | LSTail _ t => ls_kind t
  end.
```

**`discr`** — discriminator tree: how an enum's variant is read from its bytes *(lang/minirust.v:336)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L113)
```coq
Inductive discr : Set :=
| DKnown (t : Z)
| DInvalid
| DBranch (offset : nat) (it : IntType) (fallback : discr) (children : list ((Z * Z) * discr)).
```

**`mty_size`** — size in bytes *(lang/minirust.v:721)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L150)
```coq
Definition mty_size (m : mty) : nat :=
  match m with
  | MInt it => int_size it
  | MBool => 1
  | MPtr pt => pt_size pt
  | MTuple _ sz _ | MEnum _ _ sz _ | MUnion _ _ sz _ => sz
  end.
```

**`pt_size`** — the size of a pointer of a pointer type (one or two pointer-sized words) *(lang/minirust.v:718)*
```coq
Definition pt_size (pt : ptr_type) : nat := if pt_kind pt is MKThin then PTR_SIZE else 2 * PTR_SIZE.
```

**`mty_align`** — alignment in bytes *(lang/minirust.v:729)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L150)
```coq
Definition mty_align (m : mty) : nat :=
  match m with
  | MInt it => int_align it
  | MBool => 1
  | MPtr _ => PTR_ALIGN
  | MTuple _ _ al | MEnum _ _ _ al | MUnion _ _ _ al => al
  end.
```

**`mty_wf`** — well-formedness of an `mty` (disjoint, aligned fields; sound discriminator) *(lang/minirust.v:1328)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L139)
```coq
Inductive mty_wf : mty → Prop :=
| MInt_wf it : mty_wf (MInt it)
| MBool_wf : mty_wf MBool
| MPtr_wf pt : mty_wf (MPtr pt)
| MTuple_wf fs sz al :
    fields_disjoint fs →
    Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs →
    Forall (λ f, mty_wf f.2) fs →
    tuple_align_ok fs sz al →
    mty_wf (MTuple fs sz al)
| MEnum_wf vars d sz al :
    enum_layout_ok vars d sz →
    Forall (λ v, mty_wf v.1.1) vars →
    enum_align_ok vars d sz al →
    mty_wf (MEnum vars d sz al)
| MUnion_wf fs chs sz al :
    union_layout_ok fs chs sz →
    Forall (λ f, mty_wf f.2) fs →
    tuple_align_ok fs sz al →
    mty_wf (MUnion fs chs sz al).
```

**`val_wf`** — a value fits an `mty` *(lang/minirust.v:1589)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L541)
```coq
Inductive val_wf : mty → Value → Prop :=
| VInt_wf it z : int_in_range it z → val_wf (MInt it) (VInt z)
| VBool_wf b : val_wf MBool (VBool b)
| VPtr_wf pt l : pt_kind pt = MKThin → ptr_valid l → val_wf (MPtr pt) (VPtr l)
| VWPtr_len_wf pt l n :
    pt_kind pt = MKLen → ptr_valid l → int_in_range usize n → val_wf (MPtr pt) (VWPtr l (VMLen n))
| VWPtr_vtable_wf pt l vtable :
    pt_kind pt = MKVtable → ptr_valid l → ptr_valid vtable → val_wf (MPtr pt) (VWPtr l (VMVtable vtable))
| VTuple_wf fs sz al vs :
    Forall2 (λ f v, val_wf f.2 v) fs vs → val_wf (MTuple fs sz al) (VTuple vs)
| VVariant_wf vars d sz al t vm o tg v :
    0 ≤ t → vars !! Z.to_nat t = Some (vm, o, tg) → val_wf vm v →
    val_wf (MEnum vars d sz al) (VVariant t v)
| VUnion_wf fs chs sz al cs :
    Forall2 (λ c ch, length c = ch.2) cs chs → val_wf (MUnion fs chs sz al) (VUnion cs).
```

**`thin_ptr_aligned`** — the address of `l` is a multiple of `a` (MiniRust has no separate predicate: the linked alignment check is part of `load`) *(lang/lang.v:348)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L260-L262) [(libspecr link, align.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/align.rs?plain=1#L78-L81)
```coq
Definition thin_ptr_aligned (l : thin_ptr) (a : nat) : Prop := (Z.of_nat a | l.2).
```

### Encoding and decoding

**`encode_value`** — bytes of a value *(lang/minirust.v:1769)*
```coq
Fixpoint encode_value (m : mty) (v : Value) : list (AbstractByte) :=
  match m, v with
  | MInt it, VInt z => encode_int it z
  | MBool, VBool b => encode_bool b
  | MPtr pt, v => encode_pval pt v
  | MTuple fs sz _, VTuple vs =>
      (fix go fs vs := match fs, vs with
        | (offset, fm) :: fs, fv :: vs => list_inserts offset (encode_value fm fv) (go fs vs)
        | _, _ => replicate sz Uninit end) fs vs
  | MEnum vars _ sz _, VVariant t d =>
      (fix pick vars n := match vars, n with
        | [], _ => replicate sz Uninit
        | (vm, o, tg) :: _, O =>
            write_tagger tg (list_inserts o (encode_value vm d) (replicate sz Uninit))
        | _ :: vars, S n => pick vars n end) vars (Z.to_nat t)
  | MUnion _ chs sz _, VUnion cs => fill_fields (zip chs.*1 cs) (replicate sz Uninit)
  | _, _ => replicate (mty_size m) Uninit
  end.
```

**`encode_pval`** — the bytes of a pointer value: the thin pointer, then the metadata (a `usize` or a thin vtable pointer) *(lang/minirust.v:1724)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L46)
```coq
Definition encode_pval (pt : ptr_type) (v : Value) : list (AbstractByte) :=
  match pt_kind pt, v with
  | MKThin, VPtr l => encode_ptr l
  | MKLen, VWPtr l (VMLen n) => encode_ptr l ++ encode_int usize n
  | MKVtable, VWPtr l (VMVtable vtable) => encode_ptr l ++ encode_ptr vtable
  | _, _ => replicate (pt_size pt) Uninit
  end.
```

**`decode_value`** — value of a byte list (partial) *(lang/minirust.v:1788)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L40)
```coq
Fixpoint decode_value (m : mty) bs : option Value :=
  match m with
  | MInt it => VInt <$> decode_int it bs
  | MBool => VBool <$> decode_bool bs
  | MPtr pt => decode_pval pt bs
  | MTuple fs sz _ =>
      if decide (length bs = sz) then
        VTuple <$> (fix go fs := match fs with
          | [] => Some []
          | (offset, fm) :: fs =>
              v ← decode_value fm (list_slice offset (mty_size fm) bs);
              vs ← go fs; Some (v :: vs) end) fs
      else None
  | MEnum vars d sz _ =>
      if decide (length bs = sz) then
        t ← decode_discr d bs;
        if decide (0 ≤ t) then
          (fix pick vars n := match vars, n with
            | [], _ => None
            | (vm, o, _) :: _, O =>
                VVariant t <$> decode_value vm (list_slice o (mty_size vm) bs)
            | _ :: vars, S n => pick vars n end) vars (Z.to_nat t)
        else None
      else None
  | MUnion _ chs sz _ =>
      if decide (length bs = sz) then Some (VUnion (union_chunks chs bs)) else None
  end.
```

**`decode_pval`** — the pointer value of a byte list at a pointer type *(lang/minirust.v:1732)*
```coq
Definition decode_pval (pt : ptr_type) bs : option Value :=
  match pt_kind pt with
  | MKThin => VPtr <$> decode_ptr bs
  | MKLen =>
      if decide (length bs = 2 * PTR_SIZE)%nat then
        l ← decode_ptr (list_slice 0 PTR_SIZE bs);
        n ← decode_int usize (list_slice PTR_SIZE PTR_SIZE bs);
        Some (VWPtr l (VMLen n))
      else None
  | MKVtable =>
      if decide (length bs = 2 * PTR_SIZE)%nat then
        l ← decode_ptr (list_slice 0 PTR_SIZE bs);
        vtable ← decode_ptr (list_slice PTR_SIZE PTR_SIZE bs);
        Some (VWPtr l (VMVtable vtable))
      else None
  end.
```

**`decode_encode_value`** — decoding inverts encoding *(lang/minirust.v:2643)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L759)
```coq
Theorem decode_encode_value m v :
  mty_wf m →
  val_wf m v →
  decode_value m (encode_value m v) = Some v.
```

**`length_encode_value`** — encodings have the size of the `mty` *(lang/minirust.v:1884)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L627)
```coq
Lemma length_encode_value m v : length (encode_value m v) = mty_size m.
```

**`decode_value_mono`** — decoding is monotone in byte definedness (more-defined bytes decode to a more-defined value, `value_le`) *(lang/minirust.v:2287)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L756)
```coq
Theorem decode_value_mono m bs1 bs2 v1 :
  bytes_le bs1 bs2 →
  decode_value m bs1 = Some v1 →
  ∃ v2, decode_value m bs2 = Some v2 ∧ value_le v1 v2.
```

**`decode_value_wf`** — decoded values are well formed (MiniRust states this in prose: a successful `decode` gives a well-formed value) *(lang/minirust.v:2701)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L469-L470)
```coq
Theorem decode_value_wf m bs v :
  mty_wf m →
  decode_value m bs = Some v →
  val_wf m v.
```

**`decode_value_length`** — only lists of the right size decode *(lang/minirust.v:2252)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L628)
```coq
Lemma decode_value_length m bs v :
  decode_value m bs = Some v →
  length bs = mty_size m.
```

**`ptr_frag`** — the provenance fragment of the byte at position `i` of a pointer *(lang/minirust.v:1687)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L137-L140)
```coq
Definition ptr_frag (l : thin_ptr) (i : nat) : option provenance_frag := (λ b, (b, i)) <$> provenance_of l.
```

**`encode_ptr`** — the bytes of a pointer: its address, each byte with its provenance fragment *(lang/minirust.v:1691)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L135)
```coq
Definition encode_ptr (l : thin_ptr) : list (AbstractByte) :=
  zip_with Init (le_digits PTR_SIZE l.2) (ptr_frag l <$> seq 0 PTR_SIZE).
```

**`ptr_provenance`** — the provenance of the bytes of a pointer: `b` if byte `i` has the fragment `(b, i)` for every `i`, else none *(lang/minirust.v:1701)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L117-L131)
```coq
Definition ptr_provenance bs : option block :=
  match bs with
  | Init _ (Some (b, _)) :: _ =>
      if decide (byte_provenance <$> bs = (λ i, Some (b, i)) <$> seq 0 (length bs)) then Some b
      else None
  | _ => None
  end.
```

**`decode_ptr`** — a pointer from its bytes: a non-null address and `ptr_provenance` (no provenance for mixed provenances, as MiniRust) *(lang/minirust.v:1713)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L112)
```coq
Definition decode_ptr bs : option thin_ptr :=
  if decide (length bs = PTR_SIZE) then
    ds ← mapM byte_of bs;
    if decide (le_value ds = 0) then None
    else Some (default no_provenance (ptr_provenance bs), le_value ds)
  else None.
```

### Layouts

**`struct_layout`** — field offsets, size and alignment of a struct (MiniRust computes no layout: a tuple type lists its field offsets, `Type::Tuple`, and its head layout, `TupleHeadLayout`) *(lang/minirust.v:403)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L31-L41) [(MiniRust link, pointer.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/pointer.md?plain=1#L78)
```coq
Record struct_layout := SL { sl_offsets : list nat; sl_size : nat; sl_align : nat }.
```

**`sl_wf`** — the layout fits the field `mty`s *(lang/minirust.v:2774)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L150)
```coq
Definition sl_wf (L : struct_layout) (ms : list mty) : Prop :=
  length L.(sl_offsets) = length ms ∧ mty_wf (sl_mty L ms).
```

**`struct_mty`** — the `mty` of a struct with layout `L` (normalized by `struct_lay`) *(lang/minirust.v:2905)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L31)
```coq
Definition struct_mty (L : struct_layout) (ms : list mty) : mty := sl_mty (struct_lay L ms) ms.
```

**`c_layout`** — the C (repr(C)) layout *(lang/minirust.v:2809)*
```coq
Definition c_layout (ms : list mty) : struct_layout :=
  SL (c_offsets 0 ms) (align_up (c_end 0 ms) (c_align ms)) (c_align ms).
```

**`c_layout_wf`** — the C layout is well formed *(lang/minirust.v:2873)*
```coq
Lemma c_layout_wf ms :
  Forall mty_wf ms →
  sl_wf (c_layout ms) ms.
```

**`enum_layout`** — variant payload offsets, taggers, discriminator, size and alignment of an enum *(lang/minirust.v:3169)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L69)
```coq
Record enum_layout := EnumL {
  el_vars : list (nat * tagger); el_discr : discr; el_size : nat; el_align : nat }.
```

**`el_wf`** — the enum layout fits the variants *(lang/minirust.v:3178)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L215)
```coq
Definition el_wf (EL : enum_layout) (ms : list mty) : Prop :=
  length EL.(el_vars) = length ms ∧ mty_wf (el_mty EL ms).
```

**`enum_lay`** — the effective enum layout: `EL` if well formed and valid for the payloads' possible bytes, else tagged *(lang/minirust.v:3447)*
```coq
Definition enum_lay (EL : enum_layout) (ms : list mty) (pbs : list pbytes) : enum_layout :=
  if decide (el_wf EL ms ∧ discr_valid EL pbs) then EL else tagged_layout ms.
```

**`enum_mty`** — the `mty` of an enum with layout `EL` *(lang/minirust.v:3449)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L69)
```coq
Definition enum_mty (EL : enum_layout) (ms : list mty) (pbs : list pbytes) : mty :=
  el_mty (enum_lay EL ms pbs) ms.
```

**`tagged_layout`** — the default tagged layout (tag at offset 0) *(lang/minirust.v:3198)*
```coq
Definition tagged_layout (ms : list mty) : enum_layout :=
  EnumL (imap (λ i _, (tagged_offset ms, [(0%nat, enum_tag (length ms), Z.of_nat i)])) ms)
    (seq_discr (length ms))
    (align_up (tagged_offset ms + list_max (mty_size <$> ms)) (tagged_align ms))%nat
    (tagged_align ms).
```

**`tagged_layout_wf`** — the tagged layout is well formed *(lang/minirust.v:3288)*
```coq
Lemma tagged_layout_wf ms :
  Forall mty_wf ms →
  el_wf (tagged_layout ms) ms.
```

**`null_niche_layout`** — the null-pointer niche layout of `Option<Box<_>>` *(lang/minirust.v:3480)*
```coq
Definition null_niche_layout : enum_layout :=
  EnumL [(0%nat, [(0%nat, usize, 0)]); (0%nat, [])]
    (DBranch 0 usize (DKnown 1) [((0, 1), DKnown 0)]) PTR_SIZE PTR_ALIGN.
```

**`null_niche_wf`** — the niche layout is well formed *(lang/minirust.v:3557)*
```coq
Lemma null_niche_wf pt :
  pt_kind pt = MKThin →
  el_wf null_niche_layout [MTuple [] 0 1; MPtr pt].
```

**`array_mty`** — `[m; n]` as a tuple of `n` equally spaced fields *(lang/minirust.v:3005)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L42)
```coq
Definition array_mty (m : mty) (n : nat) : mty :=
  sl_mty (array_layout n (mty_size m) (mty_align m)) (replicate n m).
```

**`array_layout_wf`** — the array layout is well formed *(lang/minirust.v:3022)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L177)
```coq
Lemma array_layout_wf m n :
  mty_wf m →
  sl_wf (array_layout n (mty_size m) (mty_align m)) (replicate n m).
```

### Unions

MiniRust unions (`design_docs/unions.md`): `MUnion fields chunks size align`, value `VUnion` (one byte list per chunk). Decoding always succeeds (no validity, no niche) and keeps only the chunks; encoding writes the chunks over `Uninit`.

**`union_layout_ok`** — the layout conditions of a union: fields within the size, disjoint chunks within the size *(lang/minirust.v:1321)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L186)
```coq
Definition union_layout_ok (fs : list (nat * mty)) (chs : list (nat * nat)) (sz : nat) : Prop :=
  Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs ∧ ranges_disjoint chs ∧
  Forall (λ c, c.1 + c.2 ≤ sz)%nat chs.
```

**`union_chunks`** — the chunks of the bytes of a union *(lang/minirust.v:1766)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L323)
```coq
Definition union_chunks (chs : list (nat * nat)) bs : list (list AbstractByte) :=
  (λ ch, list_slice ch.1 ch.2 bs) <$> chs.
```

**`value_le`** — MiniRust's "less defined" order on values (pointwise on union chunks) *(lang/minirust.v:1626)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L715)
```coq
Inductive value_le : Value → Value → Prop :=
| VInt_le z : value_le (VInt z) (VInt z)
| VBool_le b : value_le (VBool b) (VBool b)
| VPtr_le l : value_le (VPtr l) (VPtr l)
| VWPtr_le l m : value_le (VWPtr l m) (VWPtr l m)
| VTuple_le vs1 vs2 : Forall2 value_le vs1 vs2 → value_le (VTuple vs1) (VTuple vs2)
| VVariant_le t v1 v2 : value_le v1 v2 → value_le (VVariant t v1) (VVariant t v2)
| VUnion_le cs1 cs2 : Forall2 bytes_le cs1 cs2 → value_le (VUnion cs1) (VUnion cs2).
```

**`mty_used`** — the bytes that decoding may read *(lang/minirust.v:3679)*
```coq
Fixpoint mty_used (m : mty) : list (nat * nat) :=
  match m with
  | MInt it => [(0%nat, int_size it)]
  | MBool => [(0%nat, 1%nat)]
  | MPtr pt => [(0%nat, pt_size pt)]
  | MTuple fs _ _ =>
      (fix go fs := match fs with
        | [] => [] | (o, f) :: fs => shift_ranges o (mty_used f) ++ go fs end) fs
  | MEnum vars d _ _ =>
      ((λ r, (r.1, int_size r.2)) <$> discr_reads d) ++
      (fix go vars := match vars with
        | [] => [] | (vm, o, _) :: vars => shift_ranges o (mty_used vm) ++ go vars end) vars
  | MUnion _ chs _ _ => chs
  end.
```

**`union_layout`** — field offsets, chunks, size and alignment of a union *(lang/minirust.v:3793)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L54)
```coq
Record union_layout := UnionL {
  ul_offsets : list nat;              (* the offsets of the fields *)
  ul_chunks : list (nat * nat);    (* the chunks: offset and length *)
  ul_size : nat;
  ul_align : nat }.
```

**`ul_wf`** — the union layout fits the fields and covers them (the bytes each field's decoding reads lie in the chunks) (MiniRust's check is the `Union` case of `check_wf`; it checks that the fields fit, and the covering condition is only a FIXME there) *(lang/minirust.v:3807)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L186)
```coq
Definition ul_wf (UL : union_layout) (ms : list mty) : Prop :=
  length UL.(ul_offsets) = length ms ∧ mty_wf (ul_mty UL ms) ∧ ul_covered UL ms.
```

**`ul_covered`** — coverage: the used bytes of each field lie in the chunks *(lang/minirust.v:3805)*
```coq
Definition ul_covered (UL : union_layout) (ms : list mty) : Prop :=
  Forall2 (λ o m, ranges_sub (shift_ranges o (mty_used m)) UL.(ul_chunks)) UL.(ul_offsets) ms.
```

**`c_union_layout`** — the repr(C) union layout: every field at 0, one chunk *(lang/minirust.v:3816)*
```coq
Definition c_union_layout (ms : list mty) : union_layout :=
  UnionL (replicate (length ms) 0%nat) [(0%nat, c_union_size ms)] (c_union_size ms) (c_align ms).
```

**`c_union_layout_wf`** — the repr(C) union layout is well formed *(lang/minirust.v:3826)*
```coq
Lemma c_union_layout_wf ms :
  Forall mty_wf ms →
  ul_wf (c_union_layout ms) ms.
```

**`union_lay`** — the effective union layout: `UL` if well formed, else repr(C) *(lang/minirust.v:3858)*
```coq
Definition union_lay (UL : union_layout) (ms : list mty) : union_layout :=
  if decide (ul_wf UL ms) then UL else c_union_layout ms.
```

**`union_mty`** — the `mty` of a union with layout `UL` *(lang/minirust.v:3860)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L54)
```coq
Definition union_mty (UL : union_layout) (ms : list mty) : mty := ul_mty (union_lay UL ms) ms.
```

### Possible bytes

**`pbytes`** — a computable description of the possible byte lists of a value (for niche checks) *(lang/minirust.v:871)*
```coq
Inductive pbytes : Set :=
| PBAny (n : nat)
| PBInt (it : IntType) (lo hi : Z)
| PBBool
| PBPtr
| PBTuple (fs : list (nat * pbytes)) (sz : nat)
| PBEnum (d : discr) (vs : list (nat * pbytes)) (sz : nat).
```

**`pb_sem`** — the byte lists that a description allows *(lang/minirust.v:2390)*
```coq
Fixpoint pb_sem (p : pbytes) bs : Prop :=
  match p with
  | PBAny n => length bs = n
  | PBInt it lo hi => ∃ z, decode_int it bs = Some z ∧ lo ≤ z < hi
  | PBBool => is_Some (decode_bool bs)
  | PBPtr => ∃ l, decode_ptr bs = Some l ∧ ptr_valid l
  | PBTuple fs sz => length bs = sz ∧
      (fix go fs := match fs with
        | [] => True | (o, f) :: fs => pb_sem f (list_slice o (pb_size f) bs) ∧ go fs end) fs
  | PBEnum d vs sz => length bs = sz ∧ ∃ i, decode_discr d bs = Some (Z.of_nat i) ∧
      (fix pick vs i := match vs, i with
        | [], _ => False
        | (o, f) :: _, O => pb_sem f (list_slice o (pb_size f) bs)
        | _ :: vs, S i => pick vs i end) vs i
  end.
```

**`pb_read`** — the valid reads of a description: integer ranges at offsets *(lang/minirust.v:906)*
```coq
Fixpoint pb_read (p : pbytes) (offset : nat) (it : IntType) : option (Z * Z) :=
  match p with
  | PBInt it' lo hi =>
      if decide (offset = 0%nat ∧ it' = it ∧ (0 < int_size it)%nat) then Some (lo, hi) else None
  | PBBool => if decide (offset = 0%nat ∧ int_size it = 1%nat) then Some (0, 2) else None
  | PBPtr => if decide (offset = 0%nat ∧ it = usize) then Some (1, int_modulus usize) else None
  | PBTuple fs _ =>
      (fix go fs := match fs with
        | [] => None
        | (o, f) :: fs =>
            if decide (o ≤ offset ∧ offset + int_size it ≤ o + pb_size f)%nat
            then pb_read f (offset - o) it else go fs
        end) fs
  | PBAny _ | PBEnum _ _ _ => None
  end.
```

**`discr_valid`** — the discriminator of an enum layout is uniform and gives each variant, for payloads with the given possible bytes *(lang/minirust.v:3396)*
```coq
Definition discr_valid (EL : enum_layout) (pbs : list pbytes) : Prop :=
  discr_uniform_pb (el_vars_pb EL pbs) EL.(el_size) EL.(el_discr) ∧
  discr_ok_pb (el_vars_pb EL pbs) EL.(el_discr).
```

### Expressions

**`expr`** — the expression language; the MiniRust layer adds typed memory accesses (MiniRust has separate value expressions, `ValueExpr`, and statements, `Statement`) *(lang/lang.v:75)* [(MiniRust link, syntax.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/syntax.md?plain=1#L17) [(MiniRust link, syntax.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/syntax.md?plain=1#L285)
```coq
Inductive expr :=
| Var (x : string)
| Rec (f : binder) (xl : list binder) (e : expr)
| BinOp (op : bin_op) (e1 e2 : expr)
| NdInt
| App (e : expr) (el : list expr)
| Alloc (e1 e2 : expr)
| Free (e1 e2 e3 : expr)
| Case (e : expr) (el : list expr)
| Fork (e : expr)
| GlobalLock
| GlobalUnlock
(* MiniRust layer *)
| MLit (v : Value)
| Load (o : order) (m : mty) (e : expr)
| Store (o : order) (m : mty) (e1 e2 : expr)
| MemCopy (o : order) (m : mty) (e1 e2 : expr)
| MkTuple (el : list expr)
| Proj (i : nat) (e : expr)
| MkVariant (t : Z) (e : expr)
| VariantTag (e : expr)
| VariantData (e : expr)
| MCAS (m : mty) (e0 e1 e2 : expr)
| GetDiscr (m : mty) (e : expr)
| MkUnion (m : mty) (i : nat) (e : expr)
(** MiniRust's unary operators ([minirust_ops.v]) *)
| UnOp (op : un_op) (e : expr)
(** Function pointers ([design_docs/function-pointers.md]): [FnAlloc e] ([&ᶠ e]) is a pointer
    to a new function allocation of the closure [e]; [FnLoad e] ([*ᶠ e]) is the closure of
    the function pointer [e]. *)
| FnAlloc (e : expr)
| FnLoad (e : expr)
(** Vtables ([design_docs/vtables.md]): [VtableAlloc sz al e] is a pointer to a new vtable of
    the size [sz], the alignment [al] and the method pointers of the tuple [e]. *)
| VtableAlloc (sz al : nat) (e : expr)
(** MiniRust's [Abort] intrinsic: the machine stops, without UB ([AbortS], [aborted_cfg] and
    [machine_step] of [adequacy.v]). *)
| Abort.
```

**`order`** — access orders: sequentially consistent or non-atomic *(lang/lang.v:64)* [(MiniRust link, concurrent.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/concurrent.md?plain=1#L15)
```coq
Inductive order : Set :=
| ScOrd | Na1Ord | Na2Ord.
```

**`read_copy`** — `!ᶜ{m} e`: copy out of a place (non-atomic typed `Load`) *(lang/lang.v:121)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L147)
```coq
Definition read_copy (m : mty) (e : expr) : expr := Load Na1Ord m e.
```

**`read_move`** — `!ᵐ{m} e`: move out of a place *(lang/lang.v:127)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L147)
```coq
Definition read_move (m : mty) (e : expr) : expr := Load Na1Ord m e.
```

**`write`** — `e1 <-{m} e2`: write into a place (non-atomic typed `Store`) *(lang/lang.v:132)* [(MiniRust link, statements.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/statements.md?plain=1#L32)
```coq
Definition write (m : mty) (e1 e2 : expr) : expr := Store Na1Ord m e1 e2.
```

**`memcpy`** — `e1 <-ᵇ{m} e2`: untyped byte copy between places (MIR's `CopyNonOverlapping`; no check of the copied bytes) *(lang/lang.v:1464)*
```coq
Definition memcpy (m : mty) (e1 e2 : expr) : expr :=
  MemCopy Na1Ord m (place_addr e1) (place_addr e2).
```

**`share`** — `&ˢ e`: create a shared reference (a no-op at runtime) *(lang/lang.v:1443)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L163)
```coq
Definition share (e : expr) : expr := place_addr e.
```

**`skips`** — `k` steps before `e` (the steps of the share of a compound place, `lty_num_skips`) *(lang/lang.v:1448)*
```coq
Fixpoint skips (k : nat) (e : expr) : expr :=
  match k with O => e | S k => Seq Skip (skips k e) end.
```

**`max_usize`** — the largest `usize`: a slice has at most `max_usize` elements (its length is the metadata of a pointer, a `usize`), so a rule with a cost per element of a slice pays it with `skips (c * max_usize)` *(typing/place_ghost.v:26)*
```coq
Definition max_usize : nat := Z.to_nat (int_modulus usize - 1).
```

**`borrow_uniq`** — `&ᵘ e`: create a unique borrow (a no-op at runtime) *(lang/lang.v:1471)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L163)
```coq
Definition borrow_uniq (e : expr) : expr := Seq (Seq Skip Skip) e.
```

**notation `"!ᶜ{ m } e"`** *(lang/notation.v:53)*
```coq
Notation "!ᶜ{ m } e" := (read_copy m e%E)
  (at level 9, m at level 200, e at level 9, format "!ᶜ{ m }  e") : expr_scope.
```

**notation `"e1 <-{ m } e2"`** *(lang/notation.v:57)*
```coq
Notation "e1 <-{ m } e2" := (write m e1%E e2%E)
  (at level 80, m at level 200, format "e1  <-{ m }  e2") : expr_scope.
```

**notation `"e1 <-ᵇ{ n } e2"`** *(lang/notation.v:59)*
```coq
Notation "e1 <-ᵇ{ n } e2" := (memcpy n e1%E e2%E)
  (at level 80, n at level 200, format "e1  <-ᵇ{ n }  e2") : expr_scope.
```

**notation `"&ˢ e"`** *(lang/notation.v:61)*
```coq
Notation "&ˢ e" := (share e%E)
  (at level 9, e at level 9, format "&ˢ  e") : expr_scope.
```

**notation `"&ᵘ e"`** *(lang/notation.v:63)*
```coq
Notation "&ᵘ e" := (borrow_uniq e%E)
  (at level 9, e at level 9, format "&ᵘ  e") : expr_scope.
```

### Place expressions

MiniRust's place expressions (`PlaceExpr`) and their evaluation (`eval_place`) for VerusBelt's places (`typing/place_expr.v`, `design_docs/place-expressions.md`). The place context of a typing rule is translated to a `place_expr` (`pctx_place`), which evaluates to the address of the place (`pe_addr`, MiniRust's `place.ptr.thin_pointer`) or to the pointer to it (`pe_ptr`, MiniRust's `place.ptr`, used by `AddrOf`), by structural recursion. Every step decides from its own metadata kind (`pe_kind`) whether its pointer is fat (`MKLen`) or thin: a pointer stored in memory is loaded at the kind of its own referent, a field keeps the metadata only if it is the unsized tail of a struct (`widen`), the other steps drop it.

The place expressions of the place contexts of the typing rules are in [Place expressions of contexts](#place-expressions-of-contexts).

**`place_expr`** — MiniRust's place expressions for VerusBelt's places (`Local`, `Deref`, `Field`, `Downcast`, `Index`, and the slice steps); `design_docs/place-expressions.md` *(typing/place_expr.v:32)* [(MiniRust link, syntax.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/syntax.md?plain=1#L242)
```coq
Inductive place_expr : Type :=
(** An evaluated place (MiniRust's [Local], whose place is known): [e] evaluates to the pair
    of the address of the place (or of the pointer to it) and its flag [aligned]. *)
| PELocal (e: expr)
(** A value root: the pointer value [e], dereferenced without a load (see [PEDeref]). *)
| PEVal (e: expr)
(** [Deref {operand: Load {source: p}}]: the referent, of kind [k], of the pointer stored at
    the place [p] (of the value [e] itself for [p = PEVal e]); [Some ls]: the layout of the
    referent (MiniRust's [ty.layout], for the flag [aligned]); [None]: the root of a place at
    an address ([PEAt]). *)
| PEDeref (k: meta_kind) (ols: option lay_strategy) (p: place_expr)
(** [Field]: at the offset [offset]; [k ≠ MKThin]: an unsized tail, which keeps the metadata of
    [p]. *)
| PEField (offset: nat) (k: meta_kind) (p: place_expr)
(** [Downcast]: the variant [i] (the same pointer). *)
| PEDowncast (i: nat) (p: place_expr)
(* VerusBelt's slice places ([design_docs/layout-meta-and-slices.md], §8; no MiniRust
   counterpart): *)
(** The first [px] elements of the slice [p]. *)
| PESubL (px: plen) (p: place_expr)
(** The elements from [px] on of the slice [p], of elements of size [sz]. *)
| PESubR (px: plen) (sz: nat) (p: place_expr)
(** The element of a slice of one element ([Index 0]). *)
| PEElem (p: place_expr)
(** An array of [n] elements as a slice. *)
| PEUnsize (n: nat) (p: place_expr)
(** A part of [k] elements of a slice as an array of [k] elements (the same address). *)
| PEAsArray (p: place_expr)
(** [Field] of the unsized tail of a struct whose tail has a trait object: at the end [hend]
    of the head rounded up to the alignment of the tail, of layout [ls], at the metadata of [p]
    (MiniRust's [sized_head_layout.tail_offset(compute_align(tail, root.ptr.metadata))], which
    reads the vtable); it keeps the metadata, of kind [MKVtable]. *)
| PETail (hend: nat) (ls: lay_strategy) (p: place_expr)
(** [Index]: the element [px] of the slice [p], of elements of size [sz], at the offset [px]
    times [sz] (MiniRust's [eval_place] of [PlaceExpr::Index],
    [MiniRust link, expressions.md](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md#L301-L327)).
    The index is checked against the length of the slice, read from the metadata of the
    pointer to [p] ([pe_wp] at the flag [true], as [PESubR]): the program is stuck if [index >=
    length] (MiniRust: UB); the index is a [usize], so it is not negative. Deviation: the
    offset is [OffsetOp], not [ptr_offset_inbounds], as for [PESubR]. The index is not an
    [EndLength] split ([pe_wp]). *)
| PEIndex (px: plen) (sz: nat) (p: place_expr).
```

**`pe_kind`** — the metadata kind of a place *(typing/place_expr.v:84)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L183)
```coq
Definition pe_kind (p: place_expr) : meta_kind :=
  match p with
  | PEDeref k _ _ | PEField _ k _ => k
  | PESubL _ _ | PESubR _ _ _ | PEUnsize _ _ => MKLen
  | PETail _ _ _ => MKVtable
  | PELocal _ | PEVal _ | PEDowncast _ _ | PEElem _ | PEAsArray _ | PEIndex _ _ _ => MKThin
  end.
```

**`pe_align`** — MiniRust's `compute_align` of the referent of a pointer: static for a sized type or a slice, `ComputeAlign` of the metadata otherwise *(typing/place_expr.v:148)* [(MiniRust link, machine.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/machine.md?plain=1#L390)
```coq
Definition pe_align (ls: lay_strategy) (d: expr) : expr :=
  match ls with
  | LSSized _ al | LSSlice _ al => #al
  | LSDyn | LSTail _ _ => UnOp (AlignOfOp ls) (UnOp MetaOp d)
  end.
```

**`pe_aligned`** — MiniRust's flag `place.aligned` of a dereference (`AlignedOp`); `true` at the root of a place at an address *(typing/place_expr.v:173)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L257-L262)
```coq
Definition pe_aligned (k: meta_kind) (ols: option lay_strategy) (d: expr) : expr :=
  match ols with
  | None => #true
  | Some ls => BinOp AlignedOp (ptr_addr k d) (pe_align ls d)
  end.
```

**`pe_place_a`** — MiniRust's `eval_place`: the pair of the address (`pe_place_a`) or of the pointer (`pe_place_p`) of a place and its flag `aligned`, computed at each dereference and kept by the projections *(typing/place_expr.v:202)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L216)
```coq
Fixpoint pe_place_a (p: place_expr) : expr :=
  match p with
  | PELocal e => e
  | PEVal e => MkTuple [e; #true]  (* junk: a value root is not in memory *)
  | PEDeref k ols q => pe_deref_a k ols (pe_load k (pe_check (pe_place_a q)) q)
  | PEField offset _ q => pe_then (pe_place_a q) (Proj 0 "a" +ₗ #offset)
  | PEDowncast _ q | PESubL _ q | PEElem q | PEUnsize _ q | PEAsArray q => pe_place_a q
  | PESubR px sz q =>
      if px_end px then
        pe_then (pe_place_p q) (let: "f" := Proj 0 "a" in UnOp ThinPtrOp "f" +ₗ px_expr px sz)
      else pe_then (pe_place_a q) (Proj 0 "a" +ₗ px_expr px sz)
  | PETail hend ls q =>
      pe_then (pe_place_p q) (let: "f" := Proj 0 "a" in UnOp ThinPtrOp "f" +ₗ tail_offset hend ls "f")
  | PEIndex px sz q => if px_end px then pe_place_a q else pe_then (pe_place_p q) (index_ptr (Proj 0 "a") px sz)
  end
```

**`pe_place_p`** — the pointer of a place and its flag `aligned` (with `pe_place_a`) *(typing/place_expr.v:217)*
```coq
with pe_place_p (p: place_expr) : expr :=
  match p with
  | PELocal e => e
  | PEVal e => MkTuple [e; #true]
  | PEDeref k ols q => pe_deref_p k ols (pe_load k (pe_check (pe_place_a q)) q)
  | PEField offset MKThin q => pe_then (pe_place_a q) (Proj 0 "a" +ₗ #offset)
  | PEField offset ((MKLen | MKVtable) as k) q => pe_then (pe_place_p q) (widen k (Proj 0 "a") #offset)
  | PEDowncast _ q | PEElem q | PEAsArray q => pe_place_a q
  | PESubL px q =>
      if px_end px then
        pe_then (pe_place_p q)
          (let: "f" := Proj 0 "a" in BinOp (ConstructWideOp (PTRaw MKLen)) (UnOp ThinPtrOp "f") (px_cnt px))
      else pe_then (pe_place_a q) (BinOp (ConstructWideOp (PTRaw MKLen)) (Proj 0 "a") (px_cnt px))
  | PESubR px sz q => pe_then (pe_place_p q) (sub_ptr (Proj 0 "a") px sz)
  | PEUnsize n q => pe_then (pe_place_a q) (BinOp (ConstructWideOp (PTRaw MKLen)) (Proj 0 "a") #n)
  | PETail hend ls q => pe_then (pe_place_p q) (widen MKVtable (Proj 0 "a") (tail_offset hend ls "f"))
  | PEIndex px sz q => if px_end px then pe_place_a q else pe_then (pe_place_p q) (index_ptr (Proj 0 "a") px sz)
  end.
```

**`PEAt`** — the root of a place at the address `e` (MiniRust's `Local`: not checked) *(typing/place_expr.v:77)*
```coq
Notation PEAt e := (PEDeref MKThin None (PEVal e)).
```

**`PEPtr`** — the checked dereference of the pointer at the place `r` to a referent of type `𝔄` *(typing/place_expr.v:81)*
```coq
Notation PEPtr 𝔄 r := (PEDeref (syn_kind 𝔄) (Some (lm_strategy (syn_meta 𝔄))) r).
```

**`pe_deref_a`** — the dereference of the pointer `e` to a referent of kind `k`: its address and the flag `aligned` *(typing/place_expr.v:182)*
```coq
Notation pe_deref_a k ols e :=
  (let: "d" := e in MkTuple [ptr_addr k "d"; pe_aligned k ols "d"])%E.
```

**`pe_deref_p`** — the same with the pointer `e` itself *(typing/place_expr.v:184)*
```coq
Notation pe_deref_p k ols e := (let: "d" := e in MkTuple ["d"; pe_aligned k ols "d"])%E.
```

**`pe_then`** — a projection: the address `e'` of the projected place, the flag `aligned` kept *(typing/place_expr.v:188)*
```coq
Notation pe_then e e' := (let: "a" := e in MkTuple [e'; Proj 1 "a"])%E.
```

**`pe_check`** — the address of an evaluated place, stuck if it is not aligned *(typing/place_expr.v:193)*
```coq
Notation pe_check e := (let: "p" := e in if: Proj 1 "p" then Proj 0 "p" else stuck_term)%E.
```

**`pe_addr`** — the address of a place for an access (MiniRust's `place.ptr.thin_pointer`), after the check of `place.aligned` *(typing/place_expr.v:238)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L139)
```coq
Definition pe_addr (p: place_expr) : expr := pe_check (pe_place_a p).
```

**`pe_ptr`** — the pointer to a place (MiniRust's `place.ptr`, used by `AddrOf`, which ignores `aligned`): fat exactly for a place of kind `MKLen` *(typing/place_expr.v:239)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L216)
```coq
Definition pe_ptr (p: place_expr) : expr := Proj 0 (pe_place_p p).
```

**`ptr_addr`** — the address of the referent of a pointer value of kind `k` (MiniRust's `thin_pointer`): the value itself, or the address `Proj 0 v` of a fat pointer *(typing/place_expr.v:97)* [(MiniRust link, pointer.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/pointer.md?plain=1#L48)
```coq
Definition ptr_addr (k: meta_kind) (v: expr) : expr :=
  match k with MKThin => v | MKLen | MKVtable => UnOp ThinPtrOp v end.
```

**`pe_load`** — MiniRust's `Load {source: q}` of a pointer of kind `k`; a value root (`PEVal`) is not loaded *(typing/place_expr.v:122)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L147)
```coq
Definition pe_load (k: meta_kind) (pa: expr) (q: place_expr) : expr :=
  match q with PEVal e => e | _ => Load Na1Ord (ptr_mty k) pa end.
```

**`widen`** — MiniRust's `ptr.widen(root.ptr.metadata)` for a tail field: the pointer evaluated once *(typing/place_expr.v:127)* [(MiniRust link, pointer.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/pointer.md?plain=1#L61)
```coq
Definition widen (k: meta_kind) (v offset: expr) : expr :=
  (let: "f" := v in
   BinOp (ConstructWideOp (PTRaw k)) (UnOp ThinPtrOp "f" +ₗ offset) (UnOp MetaOp "f"))%E.
```

**`sub_ptr`** — the pointer to a slice without its first `px` elements (`PESubR`) *(typing/place_expr.v:132)*
```coq
Definition sub_ptr (v: expr) (px: plen) (sz: nat) : expr :=
  (let: "f" := v in
   BinOp (ConstructWideOp (PTRaw MKLen)) (UnOp ThinPtrOp "f" +ₗ px_expr px sz)
     (BinOp (IntOp ISub usize) (UnOp MetaOp "f") (px_cnt px)))%E.
```

**`px_cnt`** — the number of elements `px`: a constant, or the value of its path *(typing/place_expr.v:104)*
```coq
Definition px_cnt (px: plen) : expr :=
  match px with
  | ConstLength n => #n
  | VariableLength p => p
  | EndLength k => BinOp (IntOp ISub usize) (UnOp MetaOp "f") #k
  end.
```

**`px_expr`** — the offset of the right part of a split slice: `px` times the element size *(typing/place_expr.v:113)*
```coq
Definition px_expr (px: plen) (sz: nat) : expr :=
  match px with
  | ConstLength n => #(n * sz)%nat
  | VariableLength p => (p * #sz)%E
  | EndLength k => (BinOp (IntOp ISub usize) (UnOp MetaOp "f") #k * #sz)%E
  end.
```

**`index_ptr`** — the address of the element `px` of a slice (`PEIndex`), stuck unless the index is below the length (MiniRust's bounds check of `Index`) *(typing/place_expr.v:140)*
```coq
Definition index_ptr (v: expr) (px: plen) (sz: nat) : expr :=
  (let: "f" := v in
   if: px_cnt px < UnOp MetaOp "f" then UnOp ThinPtrOp "f" +ₗ px_expr px sz else stuck_term)%E.
```

### Operational semantics

`head_step` (`lang/lang.v`) is the per-thread head reduction. Non-atomic accesses go through two steps (`Na1Ord`, then `Na2Ord`) and take a read/write lock on the bytes, so a racing access gets stuck (data races are undefined behaviour). `Alloc n a` returns a fresh block, `Free n a l` requires the whole block; `MCAS m` compares the decoded values.

**`head_step`** — head reduction: expression, state → observations (none), expression, state, forked threads *(lang/lang.v:694)*
```coq
Inductive head_step : expr → state → list Empty_set → expr → state → list expr → Prop :=
| BinOpS op l1 l2 l' σ :
    bin_op_eval σ op l1 l2 l' →
    head_step (BinOp op (MLit l1) (MLit l2)) σ [] (MLit l') σ []
| NdIntS z σ :
    head_step NdInt σ [] (MLit (VInt z)) σ []
| BetaS f xl e e' el σ:
    Forall (λ ei, is_Some (to_val ei)) el →
    Closed (f :b: xl +b+ []) e →
    subst_l (f::xl) (Rec f xl e :: el) e = Some e' →
    head_step (App (Rec f xl e) el) σ [] e' σ []
| AllocS n a l σ :
    0 < n → int_in_range isize n → is_pow2 (Z.to_nat a) → 0 < a → alloc_ok σ n a l →
    head_step (Alloc (MLit $ VInt n) (MLit $ VInt a)) σ
              []
              (MLit $ VPtr l)
              (State (init_mem l (Z.to_nat n) σ.(st_mem)) σ.(st_lock) σ.(st_fns)
                (<[l.1 := Z.to_nat a]> σ.(st_align)))
              []
(** An allocation for which there is no free valid range of [n] addresses aligned to [a]
    (MiniRust's "out of memory") does not return. *)
| AllocOomS n a σ :
    0 < n → int_in_range isize n → is_pow2 (Z.to_nat a) → 0 < a → (¬ ∃ l, alloc_ok σ n a l) →
    head_step (Alloc (MLit $ VInt n) (MLit $ VInt a)) σ
              []
              (Alloc (MLit $ VInt n) (MLit $ VInt a)) σ
              []
(** [Free n a l] deallocates the [n] bytes of the block at [l], allocated with alignment [a]
    (MiniRust's [deallocate(ptr, size, align)]: [l] is the start of the allocation, which
    has the size [n] and was made with the alignment [a]). *)
| FreeS n a l σ :
    0 < n → is_pow2 (Z.to_nat a) → 0 < a → σ.(st_align) !! l.1 = Some (Z.to_nat a) →
    (∀ m, is_Some (σ.(st_mem) !! (l +ₗ m)) ↔ 0 ≤ m < n) →
    head_step (Free (MLit $ VInt n) (MLit $ VInt a) (MLit $ VPtr l)) σ
              []
              (MLit unitV) (free_mem l (Z.to_nat n) $σ σ)
              []
| GlobalLockS σ:
    head_step (GlobalLock) σ
              []
              (MLit (VBool σ.(st_lock))) (State σ.(st_mem) true σ.(st_fns) σ.(st_align))
              []
| GlobalUnlockS σ:
    σ.(st_lock) = true →
    head_step (GlobalUnlock) σ
              []
              (MLit unitV) (State σ.(st_mem) false σ.(st_fns) σ.(st_align))
              []
| CaseS i el e σ :
    0 ≤ i →
    el !! (Z.to_nat i) = Some e →
    head_step (Case (MLit $ VInt i) el) σ [] e σ []
| IfS (b : bool) (el : list expr) e σ :
    el !! (if b then 1 else 0)%nat = Some e →
    head_step (Case (MLit $ VBool b) el) σ [] e σ []
| ForkS e σ:
    head_step (Fork e) σ [] (MLit unitV) σ [e]
(** Typed loads and stores of any size, with a two-phase race detection (as in
    lambda-Rust), over the whole byte range, at aligned locations. A typed load checks the
    loaded value in the current heap ([check_value]); it is stuck if the check fails. *)
| LoadScS l m bs v σ :
    thin_ptr_aligned l (mty_align m) →
    mem_range is_reading σ.(st_mem) l bs → length bs = mty_size m → decode_value m bs = Some v →
    check_value σ m v →
    head_step (Load ScOrd m (MLit $ VPtr l)) σ [] (MLit v) σ []
| LoadNa1S l m bs σ :
    thin_ptr_aligned l (mty_align m) →
    mem_range is_reading σ.(st_mem) l bs → length bs = mty_size m →
    head_step (Load Na1Ord m (MLit $ VPtr l)) σ
              []
              (Load Na2Ord m (MLit $ VPtr l)) (State (mem_alter ls_inc l (mty_size m) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| LoadNa2S l m bs v σ :
    thin_ptr_aligned l (mty_align m) →
    mem_range is_reading_S σ.(st_mem) l bs → length bs = mty_size m → decode_value m bs = Some v →
    check_value σ m v →
    head_step (Load Na2Ord m (MLit $ VPtr l)) σ
              []
              (MLit v) (State (mem_alter ls_dec l (mty_size m) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| StoreScS l m e v bs σ :
    thin_ptr_aligned l (mty_align m) → to_val e = Some (MLitV v) → val_wf m v →
    mem_range (.= RSt 0) σ.(st_mem) l bs → length bs = mty_size m →
    head_step (Store ScOrd m (MLit $ VPtr l) e) σ
              []
              (MLit unitV) (State (mem_write l (encode_value m v) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| StoreNa1S l m e v bs σ :
    thin_ptr_aligned l (mty_align m) → to_val e = Some (MLitV v) → val_wf m v →
    mem_range (.= RSt 0) σ.(st_mem) l bs → length bs = mty_size m →
    head_step (Store Na1Ord m (MLit $ VPtr l) e) σ
              []
              (Store Na2Ord m (MLit $ VPtr l) e) (State (mem_alter (λ _, WSt) l (mty_size m) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| StoreNa2S l m e v bs σ :
    thin_ptr_aligned l (mty_align m) → to_val e = Some (MLitV v) → val_wf m v →
    mem_range (.= WSt) σ.(st_mem) l bs → length bs = mty_size m →
    head_step (Store Na2Ord m (MLit $ VPtr l) e) σ
              []
              (MLit unitV) (State (mem_write l (encode_value m v) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
(** [MemCopy Na1Ord m l1 l2] copies the [mty_size m] bytes at [l2] to [l1], verbatim
    (Rust's [copy_nonoverlapping::<T>(l2, l1, 1)]: both locations aligned to
    [mty_align m]). It is non-atomic: it reads [l2] and writes [l1] in two phases.
    Overlapping ranges get stuck in the second phase. The copy is untyped (MIR's
    [CopyNonOverlapping]): the bytes are not checked at [m], which only gives the size and
    the alignment. *)
| MemCopyNa1S l1 l2 m bs1 bs2 σ :
    thin_ptr_aligned l1 (mty_align m) → thin_ptr_aligned l2 (mty_align m) →
    mem_range (.= RSt 0) σ.(st_mem) l1 bs1 → length bs1 = mty_size m →
    mem_range is_reading σ.(st_mem) l2 bs2 → length bs2 = mty_size m →
    head_step (MemCopy Na1Ord m (MLit $ VPtr l1) (MLit $ VPtr l2)) σ
              []
              (MemCopy Na2Ord m (MLit $ VPtr l1) (MLit $ VPtr l2))
              (State (mem_alter (λ _, WSt) l1 (mty_size m) (mem_alter ls_inc l2 (mty_size m) σ.(st_mem)))
                 σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| MemCopyNa2S l1 l2 m bs1 bs2 σ :
    thin_ptr_aligned l1 (mty_align m) → thin_ptr_aligned l2 (mty_align m) →
    mem_range (.= WSt) σ.(st_mem) l1 bs1 → length bs1 = mty_size m →
    mem_range is_reading_S σ.(st_mem) l2 bs2 → length bs2 = mty_size m →
    head_step (MemCopy Na2Ord m (MLit $ VPtr l1) (MLit $ VPtr l2)) σ
              []
              (MLit unitV)
              (State (mem_write l1 bs2 (mem_alter ls_dec l2 (mty_size m) σ.(st_mem))) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
(** [GetDiscr m l] reads the discriminant of the enum of type [m] at [l], which must be
    aligned to the enum (as MiniRust's [GetDiscriminant], also for a discriminator without
    reads). *)
| GetDiscrS vars d sz al l σ :
    thin_ptr_aligned l al →
    head_step (GetDiscr (MEnum vars d sz al) (MLit $ VPtr l)) σ [] (discr_expr d l) σ []
(** MiniRust's unary operators ([un_op_eval] of [minirust_ops.v]) *)
| UnOpS op v v' σ :
    un_op_eval op v = Some v' → un_op_check σ op v' →
    head_step (UnOp op (MLit v)) σ [] (MLit v') σ []
(** MiniRust layer: values *)
| MkTupleS el vs σ :
    Forall2 (λ e v, to_val e = Some (MLitV v)) el vs →
    head_step (MkTuple el) σ [] (MLit (VTuple vs)) σ []
| ProjS i vs v σ :
    vs !! i = Some v →
    head_step (Proj i (MLit (VTuple vs))) σ [] (MLit v) σ []
| MkVariantS t v σ :
    head_step (MkVariant t (MLit v)) σ [] (MLit (VVariant t v)) σ []
(** MiniRust's [ValueExpr::Union] ([step/expressions.md]): the encoding of the value of
    field [i] at its offset over [Uninit], decoded at the union type (its chunks). *)
| MkUnionS fs chs sz al i o fm v σ :
    fs !! i = Some (o, fm) → val_wf fm v →
    head_step (MkUnion (MUnion fs chs sz al) i (MLit v)) σ []
      (MLit (VUnion (union_chunks chs (list_inserts o (encode_value fm v) (replicate sz Uninit))))) σ []
| VariantTagS t v σ :
    head_step (VariantTag (MLit (VVariant t v))) σ [] (MLit (VInt t)) σ []
| VariantDataS t v σ :
    head_step (VariantData (MLit (VVariant t v))) σ [] (MLit v) σ []
(** A typed compare-and-exchange [MCAS m l e1 e2]. It compares the value
    decoded at [m] from the bytes at [l] with the expected value [e1] (by equality of
    [Value]s, for any [m]; padding is not compared), and if they are equal, writes the
    encoding of the new value [e2]. It is atomic (sequentially consistent). As for the
    [CAS] of lambda-Rust, a failing [MCAS] is a read; a succeeding one is a write, which
    detects concurrent non-atomic reads by reducing to a stuck term (a succeeding and a
    failing [MCAS] are not mutually exclusive, so the racy case has to reduce explicitly
    to a stuck term). *)
| MCasFailS l m e1 v1 e2 v2 bs v σ :
    thin_ptr_aligned l (mty_align m) → to_val e1 = Some (MLitV v1) → to_val e2 = Some (MLitV v2) →
    mem_range is_reading σ.(st_mem) l bs → length bs = mty_size m → decode_value m bs = Some v →
    check_value σ m v → v ≠ v1 →
    head_step (MCAS m (MLit $ VPtr l) e1 e2) σ [] (MLit (VBool false)) σ []
| MCasSucS l m e1 v1 e2 v2 bs σ :
    thin_ptr_aligned l (mty_align m) → to_val e1 = Some (MLitV v1) → to_val e2 = Some (MLitV v2) → val_wf m v2 →
    mem_range (.= RSt 0) σ.(st_mem) l bs → length bs = mty_size m → decode_value m bs = Some v1 →
    check_value σ m v1 →
    head_step (MCAS m (MLit $ VPtr l) e1 e2) σ
              []
              (MLit (VBool true)) (State (mem_write l (encode_value m v2) σ.(st_mem)) σ.(st_lock) σ.(st_fns) σ.(st_align))
              []
| MCasStuckS l m e1 v1 e2 v2 bs σ :
    thin_ptr_aligned l (mty_align m) → to_val e1 = Some (MLitV v1) → to_val e2 = Some (MLitV v2) → val_wf m v2 →
    mem_range is_reading σ.(st_mem) l bs → length bs = mty_size m → decode_value m bs = Some v1 →
    check_value σ m v1 → ¬ mem_range (.= RSt 0) σ.(st_mem) l bs →
    head_step (MCAS m (MLit $ VPtr l) e1 e2) σ [] stuck_term σ []
(** [FnAlloc (Rec f xl e)] ([&ᶠ]) makes a new function allocation of the closure: an unused
    block, at an address available for functions ([fn_addr_ok]). *)
| FnAllocS f xl e (H : Closed (f :b: xl +b+ []) e) b a σ :
    block_unused σ b → fn_addr_ok σ a →
    head_step (FnAlloc (Rec f xl e)) σ [] (MLit (VPtr (b, a)))
      (State σ.(st_mem) σ.(st_lock) (<[b := (a, FEFn (@RecV f xl e H))]> σ.(st_fns)) σ.(st_align)) []
(** If there is no address for a function ("out of memory"), [FnAlloc] does not return. *)
| FnAllocOomS f xl e σ :
    Closed (f :b: xl +b+ []) e → (¬ ∃ a, fn_addr_ok σ a) →
    head_step (FnAlloc (Rec f xl e)) σ [] (FnAlloc (Rec f xl e)) σ []
(** [FnLoad #l] ([*ᶠ]) is the closure of the function allocation at [l]: the block and the
    address must both match (MiniRust's [fn_from_ptr]); otherwise it is stuck (UB). *)
| FnLoadS l f σ :
    σ.(st_fns) !! l.1 = Some (l.2, FEFn f) →
    head_step (FnLoad (MLit (VPtr l))) σ [] (of_val f) σ []
(** [VtableAlloc sz al (MkTuple ms)] makes a new vtable of the size [sz], the alignment [al] and
    the method pointers [ms] (MiniRust's vtables of a well-formed program: the alignment is a
    power of two that divides the size), as [FnAlloc]: in an unused block, at an address
    available for functions (MiniRust's zero-sized allocations of [AllocationKind::VTable]). *)
| VtableAllocS sz al ms b a σ :
    is_pow2 al → Nat.divide al sz → block_unused σ b → fn_addr_ok σ a →
    head_step (VtableAlloc sz al (MLit (VTuple (VPtr <$> ms)))) σ [] (MLit (VPtr (b, a)))
      (State σ.(st_mem) σ.(st_lock) (<[b := (a, FEVtable (VTable sz al ms))]> σ.(st_fns)) σ.(st_align)) []
(** If there is no address for a vtable ("out of memory"), [VtableAlloc] does not return. *)
| VtableAllocOomS sz al ms σ :
    is_pow2 al → Nat.divide al sz → (¬ ∃ a, fn_addr_ok σ a) →
    head_step (VtableAlloc sz al (MLit (VTuple (VPtr <$> ms)))) σ []
      (VtableAlloc sz al (MLit (VTuple (VPtr <$> ms)))) σ []
(** The unary operators that read a vtable ([vtable_op_eval]): the vtable at the exact pointer
    (block and address, MiniRust's [vtable_from_ptr]); otherwise they are stuck (UB). *)
| UnOpVtableS op v v' σ :
    vtable_op_eval (vtable_lookup σ) op v = Some v' →
    head_step (UnOp op (MLit v)) σ [] (MLit v') σ []
(** [Abort] (MiniRust's [Abort] intrinsic) stops the machine. A thread at [Abort] steps to
    itself without changing the state, so that it is never stuck (it is not UB); the machine
    ([machine_step] of [adequacy.v]) takes no step from a configuration with a thread at
    [Abort] ([aborted_cfg]): it is a final configuration. *)
| AbortS σ :
    head_step Abort σ [] Abort σ []
    .
```

Helpers used directly by `head_step`:

**`bin_op`** — binary operators *(lang/lang.v:56)* [(MiniRust link, syntax.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/syntax.md?plain=1#L211)
```coq
Inductive bin_op : Set :=
| MultOp | LtOp | LeOp | GtOp | GeOp | EqOp | NeOp | CmpOp | OffsetOp
| IntOp (op : int_bin_op) (it : IntType)
| IntOvfOp (op : int_overflow_op) (it : IntType)
| OffsetInbOp
| OffsetFromOp (inb nonneg : bool)
| AlignedOp
| ConstructWideOp (pt : ptr_type).
```

**`un_op`** — unary operators (MiniRust's `UnOp`, and `PointerExposeProvenance`) *(lang/minirust_ops.v:342)* [(MiniRust link, syntax.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/syntax.md?plain=1#L113)
```coq
Inductive un_op : Set :=
| IntUnOp (op : int_un_op) (it : IntType)
| IntCastOp (it : IntType)
| TransmuteOp (m1 m2 : mty)
| ThinPtrOp
| MetaOp
| SizeOfOp (ls : lay_strategy)
| AlignOfOp (ls : lay_strategy)
| ExposeOp
| VtableMethodOp (i : nat).
```

**`int_bin_op`** — MiniRust's integer operations (`IntBinOp`) *(lang/minirust_ops.v:96)* [(MiniRust link, syntax.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/syntax.md?plain=1#L136)
```coq
Inductive int_bin_op : Set :=
| IAdd | IAddUnchecked | ISub | ISubUnchecked | IMul | IMulUnchecked
| IDiv | IDivExact | IRem
| IShl | IShlUnchecked | IShr | IShrUnchecked
| IBitAnd | IBitOr | IBitXor.
```

**`int_wrap`** — MiniRust's `bring_in_bounds`: the two's complement wrapping into an integer type *(lang/minirust_ops.v:43)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L307) [(libspecr link, func.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/int/func.rs?plain=1#L110-L137)
```coq
Definition int_wrap (it : IntType) (z : Z) : Z :=
  let u := z `mod` int_modulus it in
  if int_signed it && bool_decide (int_modulus it / 2 ≤ u) then u - int_modulus it else u.
```

**`int_bin_op_eval`** — MiniRust's `eval_int_bin_op` (`None` is UB), before the wrapping *(lang/minirust_ops.v:109)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L187)
```coq
Definition int_bin_op_eval (op : int_bin_op) (it : IntType) (z1 z2 : Z) : option Z :=
  match op with
  | IAdd => Some (z1 + z2)
  | IAddUnchecked => if decide (int_in_range it (z1 + z2)) then Some (z1 + z2) else None
  | ISub => Some (z1 - z2)
  | ISubUnchecked => if decide (int_in_range it (z1 - z2)) then Some (z1 - z2) else None
  | IMul => Some (z1 * z2)
  | IMulUnchecked => if decide (int_in_range it (z1 * z2)) then Some (z1 * z2) else None
  | IDiv => if decide (z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2)) then Some (z1 ÷ z2) else None
  | IDivExact =>
      if decide (z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2) ∧ Z.rem z1 z2 = 0) then Some (z1 ÷ z2)
      else None
  | IRem => if decide (z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2)) then Some (Z.rem z1 z2) else None
  | IShl => Some (Z.shiftl z1 (z2 `mod` int_bits it))
  | IShlUnchecked => if decide (0 ≤ z2 < int_bits it) then Some (Z.shiftl z1 z2) else None
  | IShr => Some (Z.shiftr z1 (z2 `mod` int_bits it))
  | IShrUnchecked => if decide (0 ≤ z2 < int_bits it) then Some (Z.shiftr z1 z2) else None
  | IBitAnd => Some (Z.land z1 z2)
  | IBitOr => Some (Z.lor z1 z2)
  | IBitXor => Some (Z.lxor z1 z2)
  end.
```

**`int_overflow_result`** — MiniRust's `IntWithOverflow`: the wrapped result and the overflow flag *(lang/minirust_ops.v:141)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L290)
```coq
Definition int_overflow_result (op : int_overflow_op) (it : IntType) (z1 z2 : Z) : Value :=
  let r := int_overflow_op_eval op z1 z2 in
  VTuple [VInt (int_wrap it r); VBool (bool_decide (¬ int_in_range it r))].
```

**`int_overflow_layout`** — MiniRust's `IntType::with_overflow`: the layout of the result of `IntWithOverflow` *(lang/minirust_ops.v:148)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L312)
```coq
Definition int_overflow_layout (it : IntType) : struct_layout :=
  SL [0%nat; int_size it] (int_size it + int_align it) (int_align it).
```

**`addr_cmp`** — the comparison of two addresses; stuck (`None`) if one of them is outside the range of `usize` (the offsets do not wrap) *(lang/minirust_ops.v:178)*
```coq
Definition addr_cmp (l1 l2 : thin_ptr) : option comparison :=
  if decide (int_in_range usize l1.2 ∧ int_in_range usize l2.2)
  then Some (Z.compare l1.2 l2.2) else None.
```

**`meta_cmp`** — the comparison of the metadata of wide pointers (lengths) *(lang/minirust_ops.v:185)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L344-L349)
```coq
Definition meta_cmp (m1 m2 : ptr_vmeta) : option comparison :=
  match m1, m2 with
  | VMLen n1, VMLen n2 => Some (Z.compare n1 n2)
  | VMVtable l1, VMVtable l2 => addr_cmp l1 l2
  | _, _ => None
  end.
```

**`val_cmp`** — the comparison of integers, Booleans, and thin and wide pointers (by address, MiniRust's `compare_ptr`) *(lang/minirust_ops.v:196)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L354) [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L342)
```coq
Definition val_cmp (v1 v2 : Value) : option comparison :=
  match v1, v2 with
  | VInt z1, VInt z2 => Some (Z.compare z1 z2)
  | VBool b1, VBool b2 => Some (Z.compare (bool_to_Z b1) (bool_to_Z b2))
  | VPtr l1, VPtr l2 => addr_cmp l1 l2
  | VWPtr l1 m1, VWPtr l2 m2 =>
      c' ← addr_cmp l1 l2; c ← meta_cmp m1 m2;
      Some (match c' with Eq => c | c' => c' end)
  | _, _ => None
  end.
```

**`ord_result`** — the result of a comparison (MiniRust's `eval_rel_op`; `Eq`, `Ne` included) *(lang/minirust_ops.v:162)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L322)
```coq
Definition ord_result (o : ord_op) (c : comparison) : Value :=
  match o with
  | OrdLt => VBool (bool_decide (c = Lt))
  | OrdLe => VBool (bool_decide (c ≠ Gt))
  | OrdGt => VBool (bool_decide (c = Gt))
  | OrdGe => VBool (bool_decide (c ≠ Lt))
  | OrdCmp => VInt (match c with Lt => -1 | Eq => 0 | Gt => 1 end)
  | OrdEq => VBool (bool_decide (c = Eq))
  | OrdNe => VBool (bool_decide (c ≠ Eq))
  end.
```

**`bin_op_ord`** *(lang/lang.v:422)* [(MiniRust link, syntax.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/syntax.md?plain=1#L219)
```coq
Definition bin_op_ord (op : bin_op) : option ord_op :=
  match op with
  | LtOp => Some OrdLt | LeOp => Some OrdLe | GtOp => Some OrdGt | GeOp => Some OrdGe
  | CmpOp => Some OrdCmp | EqOp => Some OrdEq | NeOp => Some OrdNe
  | _ => None
  end.
```

**`thin_ptr_alive`** *(lang/lang.v:430)*
```coq
Definition thin_ptr_alive (σ : state) (l : thin_ptr) : Prop := is_Some (σ.(st_mem) !! l).
```

**`signed_deref`** — MiniRust's `signed_dereferenceable`: the range is in the live allocation *(lang/minirust_ops.v:241)* [(MiniRust link, interface.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/interface.md?plain=1#L116)
```coq
Definition signed_deref (alive : thin_ptr → Prop) (l : thin_ptr) (n : Z) : Prop :=
  ∀ i, 0 ≤ i < Z.abs n → alive (l.1, l.2 + Z.min n 0 + i).
```

**`ptr_distance`** — the distance of `PtrOffsetFrom` *(lang/minirust_ops.v:253)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L420)
```coq
Definition ptr_distance (inb : bool) (l1 l2 : thin_ptr) : Z :=
  if inb then l1.2 - l2.2 else int_wrap isize (l1.2 - l2.2).
```

**`un_op_eval`** — the evaluation of a unary operator (`None` is UB) *(lang/minirust_ops.v:362)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L10)
```coq
Definition un_op_eval (op : un_op) (v : Value) : option Value :=
  match op, v with
  | IntUnOp INeg it, VInt z => Some (VInt (int_wrap it (- z)))
  | IntUnOp IBitNot it, VInt z => Some (VInt (int_wrap it (Z.lnot z)))
  | IntUnOp ICountOnes it, VInt z => Some (VInt (count_ones it z))
  | IntCastOp it, VInt z => Some (VInt (int_wrap it z))
  | TransmuteOp m1 m2, v =>
      if decide (mty_size m1 = mty_size m2 ∧ decode_value m1 (encode_value m1 v) = Some v)
      then decode_value m2 (encode_value m1 v) else None
  | ThinPtrOp, VPtr l => Some (VPtr l)
  | ThinPtrOp, VWPtr l _ => Some (VPtr l)
  | MetaOp, VPtr _ => Some (VTuple [])
  | MetaOp, VWPtr _ m => Some (vmeta_val m)
  | SizeOfOp ls, m => (λ p, VInt (Z.of_nat p.1)) <$> ls_size_align no_vtables ls m
  | AlignOfOp ls, m => (λ p, VInt (Z.of_nat p.2)) <$> ls_size_align no_vtables ls m
  | ExposeOp, VPtr l => if decide (int_in_range usize l.2) then Some (VInt l.2) else None
  | _, _ => None
  end.
```

**`vmeta_val`** — the metadata of a wide pointer as a value (`MetaOp`) *(lang/minirust_ops.v:321)*
```coq
Definition vmeta_val (m : ptr_vmeta) : Value :=
  match m with VMLen n => VInt n | VMVtable vtable => VPtr vtable end.
```

**`val_vmeta`** — a value as the metadata of a wide pointer (`ConstructWideOp`) *(lang/minirust_ops.v:323)*
```coq
Definition val_vmeta (v : Value) : option ptr_vmeta :=
  match v with VInt n => Some (VMLen n) | VPtr vtable => Some (VMVtable vtable) | _ => None end.
```

**`vtable`** — a vtable: the size and the alignment of the concrete type and the function pointers of its methods *(lang/minirust_ops.v:272)*
```coq
Record vtable := VTable { vtable_size : nat; vtable_align : nat; vtable_methods : list thin_ptr }.
```

**`vtable_op_eval`** — the evaluation of the unary operators that read a vtable (`SizeOfOp`, `AlignOfOp` of a layout with a trait object, `VtableMethodOp i`), given the vtable lookup of the state *(lang/minirust_ops.v:389)*
```coq
Definition vtable_op_eval (vtl : thin_ptr → option vtable) (op : un_op) (v : Value) : option Value :=
  match op, v with
  | SizeOfOp ls, m =>
      if ls_dyn ls then (λ p, VInt (Z.of_nat p.1)) <$> ls_size_align vtl ls m else None
  | AlignOfOp ls, m =>
      if ls_dyn ls then (λ p, VInt (Z.of_nat p.2)) <$> ls_size_align vtl ls m else None
  | VtableMethodOp i, VPtr l => vtable ← vtl l; VPtr <$> vtable.(vtable_methods) !! i
  | _, _ => None
  end.
```

**`ls_size_align`** — MiniRust's `compute_size_and_align`, with the vtable lookup *(lang/minirust_ops.v:281)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L259)
```coq
Fixpoint ls_size_align (vtl : thin_ptr → option vtable) (ls : lay_strategy) (meta : Value)
    : option (nat * nat) :=
  match ls with
  | LSSized sz al => if meta is VTuple [] then Some (sz, al) else None
  | LSSlice esz al =>
      match meta with
      | VInt n => if decide (0 ≤ n) then Some (Z.to_nat n * esz, al)%nat else None
      | _ => None
      end
  | LSDyn => if meta is VPtr l then (λ vtable, (vtable.(vtable_size), vtable.(vtable_align))) <$> vtl l else None
  | LSTail H t =>
      '(tsz, tal) ← ls_size_align vtl t meta;
      let al := hl_full_align H tal in
      Some (align_up (hl_tail_offset H tal + tsz) al, al)
  end.
```

**`no_vtables`** — the lookup without vtables: the pure evaluation of `ComputeSize` (`un_op_eval`) *(lang/minirust_ops.v:299)*
```coq
Definition no_vtables : thin_ptr → option vtable := λ _, None.
```

**`ls_dyn`** — a layout strategy with a trait object (at the top or in a tail) *(lang/minirust_ops.v:302)*
```coq
Fixpoint ls_dyn (ls : lay_strategy) : bool :=
  match ls with LSDyn => true | LSTail _ t => ls_dyn t | _ => false end.
```

**`assume`** — MiniRust's `Assume` intrinsic: UB (stuck) if the condition is false *(lang/lang.v:1496)* [(MiniRust link, intrinsics.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/intrinsics.md?plain=1#L123)
```coq
Definition assume (e : expr) : expr := If e (MLit unitV) stuck_term.
```

**`lock_state`** — per-byte lock: being written, or read by `n` readers *(lang/lang.v:179)*
```coq
Inductive lock_state :=
| WSt | RSt (n : nat).
```

**`state`** — the byte heap (lock state and abstract byte per location), the global lock and the function heap (block ↦ address, function or vtable) (MiniRust's `BasicMemory` holds only the allocations; the lock state, the global lock and the function heap have no counterpart there) *(lang/lang.v:196)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L47)
```coq
Record state := State {
  st_mem : state';
  st_lock : bool;
  st_fns : gmap block (Z * fn_entry);
  st_align : gmap block nat;
}.
```

**`fn_entry`** — an entry of the function heap: a function (its closure) or a vtable *(lang/lang.v:184)*
```coq
Inductive fn_entry := FEFn (f : val) | FEVtable (vtable : vtable).
```

**`σ_map`** — apply a memory update to a state (`f $σ σ`) *(lang/lang.v:203)*
```coq
Definition σ_map : (state' → state') → (state → state) :=
    λ f s, State (f s.(st_mem)) s.(st_lock) s.(st_fns) s.(st_align).
```

**`init_mem`** — fill a fresh range with uninitialized bytes *(lang/lang.v:409)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L132)
```coq
Fixpoint init_mem (l:thin_ptr) (n:nat) (σ:state') : state' :=
  match n with
  | O => σ
  | S n => <[l:=(RSt 0, Uninit)]>(init_mem (l +ₗ 1) n σ)
  end.
```

**`free_mem`** — remove a range *(lang/lang.v:415)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L144)
```coq
Fixpoint free_mem (l:thin_ptr) (n:nat) (σ:state') : state' :=
  match n with
  | O => σ
  | S n => delete l (free_mem (l +ₗ 1) n σ)
  end.
```

**`addr_free`** — the addresses `[a, a + n)` are used by no block (MiniRust's `overlaps` check) *(lang/lang.v:372)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L121)
```coq
Definition addr_free (σ : state') (a : Z) (n : nat) : Prop :=
  ∀ b i, a ≤ i < a + n → σ !! (b, i) = None.
```

**`fn_addrs_free`** — no function allocation has an address in `[a, a + n)` *(lang/lang.v:377)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L71)
```coq
Definition fn_addrs_free (σ : state) (a : Z) (n : nat) : Prop :=
  ∀ b a' f, σ.(st_fns) !! b = Some (a', f) → ¬ (a ≤ a' < a + n).
```

**`alloc_ok`** — a possible result of an allocation: an empty block other than `no_provenance` and not a function block, aligned, at a valid range free of bytes and of function addresses *(lang/lang.v:384)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L113-L124)
```coq
Definition alloc_ok (σ : state) (n al : Z) (l : thin_ptr) : Prop :=
  l.1 ≠ no_provenance ∧ (∀ m, σ.(st_mem) !! (l +ₗ m) = None) ∧ σ.(st_fns) !! l.1 = None ∧
  thin_ptr_aligned l (Z.to_nat al) ∧ ptr_valid_range l (Z.to_nat n) ∧
  addr_free σ.(st_mem) l.2 (Z.to_nat n) ∧ fn_addrs_free σ l.2 (Z.to_nat n) ∧
  σ.(st_align) !! l.1 = None.
```

**`fn_addr_ok`** — an address for a function allocation: valid, not that of an allocated byte nor of another function (MiniRust's `overlaps` for zero-sized allocations) *(lang/lang.v:393)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L113-L124)
```coq
Definition fn_addr_ok (σ : state) (a : Z) : Prop :=
  ptr_valid (no_provenance, a) ∧
  (∀ b i, is_Some (σ.(st_mem) !! (b, i)) → i ≠ a) ∧
  (∀ b a' f, σ.(st_fns) !! b = Some (a', f) → a' ≠ a).
```

**`block_unused`** — a block used by neither heap (and not `no_provenance`) *(lang/lang.v:406)*
```coq
Definition block_unused (σ : state) (b : block) : Prop :=
  b ≠ no_provenance ∧ (∀ i, σ.(st_mem) !! (b, i) = None) ∧ σ.(st_fns) !! b = None.
```

**`vtable_lookup`** — the vtable at a pointer (its block and its address) *(lang/lang.v:399)*
```coq
Definition vtable_lookup (σ : state) (l : thin_ptr) : option vtable :=
  match σ.(st_fns) !! l.1 with
  | Some (a, FEVtable vtable) => if decide (a = l.2) then Some vtable else None
  | _ => None
  end.
```

**`bin_op_eval`** *(lang/lang.v:605)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L173)
```coq
Inductive bin_op_eval (σ : state) : bin_op → Value → Value → Value → Prop :=
| BinOpMult z1 z2 :
    bin_op_eval σ MultOp (VInt z1) (VInt z2) (VInt (z1 * z2))
| BinOpInt op it z1 z2 r :
    int_bin_op_eval op it z1 z2 = Some r →
    bin_op_eval σ (IntOp op it) (VInt z1) (VInt z2) (VInt (int_wrap it r))
| BinOpIntOvf op it z1 z2 :
    bin_op_eval σ (IntOvfOp op it) (VInt z1) (VInt z2) (int_overflow_result op it z1 z2)
| BinOpOrd op o v1 v2 c :
    bin_op_ord op = Some o → val_cmp v1 v2 = Some c →
    bin_op_eval σ op v1 v2 (ord_result o c)
| BinOpOffset l z :
    bin_op_eval σ OffsetOp (VPtr l) (VInt z) (VPtr $ l +ₗ z)
| BinOpOffsetInb l z :
    signed_deref (thin_ptr_alive σ) l z →
    bin_op_eval σ OffsetInbOp (VPtr l) (VInt z) (VPtr $ l +ₗ z)
(* [PtrOffsetFrom]: with [inbounds], the range between the pointers is in the allocation of
   both (so they are in the same block, unless the distance is 0, since allocations are
   disjoint) and the distance is an [isize] (MiniRust's allocations are smaller than
   [isize::MAX]). *)
| BinOpOffsetFrom (inb nonneg : bool) l1 l2 :
    (inb = true → int_in_range isize (ptr_distance inb l1 l2) ∧
      signed_deref (thin_ptr_alive σ) l1 (- ptr_distance inb l1 l2) ∧
      signed_deref (thin_ptr_alive σ) l2 (ptr_distance inb l1 l2)) →
    (nonneg = true → 0 ≤ ptr_distance inb l1 l2) →
    bin_op_eval σ (OffsetFromOp inb nonneg) (VPtr l1) (VPtr l2) (VInt (ptr_distance inb l1 l2))
| BinOpAligned l a :
    bin_op_eval σ AlignedOp (VPtr l) (VInt a) (VBool (bool_decide (a | l.2)%Z))
| BinOpWide pt l m vm :
    val_vmeta m = Some vm → check_value σ (MPtr pt) (VWPtr l vm) →
    bin_op_eval σ (ConstructWideOp pt) (VPtr l) m (VWPtr l vm).
```

**`dereferenceable`** — MiniRust's `dereferenceable`: the bytes of a range are live *(lang/lang.v:435)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L337)
```coq
Definition dereferenceable (σ : state) (l : thin_ptr) (n : nat) : Prop :=
  ∀ i : Z, 0 ≤ i < n → thin_ptr_alive σ (l +ₗ i).
```

**`check_safe_ptr`** — MiniRust's check of a reference or a box: non-null, aligned, the vtable of the metadata, inhabited pointee, and (with `full`) dereferenceable with a size at most `isize::MAX` *(lang/lang.v:443)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L505)
```coq
Definition check_safe_ptr (σ : state) (full : bool) (pi : pointee_info) (l : thin_ptr)
    (meta : Value) : Prop :=
  ∃ sz al, ls_size_align (vtable_lookup σ) pi.(pi_layout) meta = Some (sz, al) ∧
    l.2 ≠ 0 ∧ thin_ptr_aligned l al ∧ pi.(pi_inhabited) = true ∧
    (full = true → int_in_range isize (Z.of_nat sz) ∧ dereferenceable σ l sz).
```

**`check_ptr`** — MiniRust's `check_ptr` at a pointer type (dereferenceability and the size bound only for boxes and shared references to `Freeze` pointees) *(lang/lang.v:455)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L505)
```coq
Definition check_ptr (σ : state) (pt : ptr_type) (l : thin_ptr) (meta : Value) : Prop :=
  match pt with
  | PTBox pi => check_safe_ptr σ true pi l meta
  | PTRef Immutable pi => check_safe_ptr σ pi.(pi_freeze) pi l meta
  | PTRef Mutable pi => check_safe_ptr σ false pi l meta
  | PTVTablePtr => is_Some (vtable_lookup σ l)
  | PTRaw _ | PTFnPtr => True
  end.
```

**`check_value`** — MiniRust's `check_value` of a value decoded at an `mty`, run by the typed loads, the compare-and-exchange, the transmutations (`un_op_check`) and the construction of wide pointers (`ConstructWideOp`) *(lang/lang.v:468)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L541)
```coq
Fixpoint check_value (σ : state) (m : mty) (v : Value) {struct m} : Prop :=
  match m, v with
  | MPtr pt, VPtr l => check_ptr σ pt l (VTuple [])
  | MPtr pt, VWPtr l vm => check_ptr σ pt l (vmeta_val vm)
  | MTuple fs _ _, VTuple vs =>
      (fix go fs vs := match fs, vs with
        | (_, f) :: fs, w :: vs => check_value σ f w ∧ go fs vs
        | _, _ => True end) fs vs
  | MEnum vars _ _ _, VVariant t w =>
      (fix go vars i := match vars, i with
        | (vm, _, _) :: _, O => check_value σ vm w
        | _ :: vars, S i => go vars i
        | [], _ => True end) vars (Z.to_nat t)
  | _, _ => True
  end.
```

**`mty_nsafe`** — the number of shared references to `Freeze` pointees in a value of an `mty` (outside indirection): the references whose check reads their referent *(lang/lang.v:497)*
```coq
Fixpoint mty_nsafe (m : mty) : nat :=
  match m with
  | MPtr (PTRef Immutable pi) => if pi.(pi_freeze) then 1%nat else 0%nat
  | MTuple fs _ _ =>
      (fix go fs := match fs with [] => 0 | (_, f) :: fs => mty_nsafe f + go fs end)%nat fs
  | MEnum vars _ _ _ =>
      (fix go vars := match vars with
        | [] => 0 | (vm, _, _) :: vars => mty_nsafe vm `max` go vars end)%nat vars
  | _ => 0
  end.
```

**`un_op_check`** — the check of the result of a unary operator: a transmutation checks its result at the target type (MiniRust's `transmute`) *(lang/lang.v:599)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L790)
```coq
Definition un_op_check (σ : state) (op : un_op) (v : Value) : Prop :=
  match op with TransmuteOp _ m2 => check_value σ m2 v | _ => True end.
```

**`ls_inc`** *(lang/lang.v:643)*
```coq
Definition ls_inc (ls : lock_state) : lock_state :=
  match ls with RSt n => RSt (S n) | WSt => WSt end.
```

**`ls_dec`** *(lang/lang.v:645)*
```coq
Definition ls_dec (ls : lock_state) : lock_state :=
  match ls with RSt n => RSt (pred n) | WSt => WSt end.
```

**`is_reading`** *(lang/lang.v:647)*
```coq
Definition is_reading (ls : lock_state) : Prop := ∃ n, ls = RSt n.
```

**`is_reading_S`** *(lang/lang.v:648)*
```coq
Definition is_reading_S (ls : lock_state) : Prop := ∃ n, ls = RSt (S n).
```

**`mem_range`** — the bytes at `l..` are `bs`, with lock states satisfying `P` (MiniRust has no such predicate; the linked `load` reads such a range) *(lang/lang.v:651)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L253)
```coq
Fixpoint mem_range (P : lock_state → Prop) (σ : state') (l : thin_ptr) (bs : list abyte) : Prop :=
  match bs with
  | [] => True
  | b :: bs => (∃ ls, σ !! l = Some (ls, b) ∧ P ls) ∧ mem_range P σ (l +ₗ 1) bs
  end.
```

**`mem_alter`** — change the lock states of a range *(lang/lang.v:658)*
```coq
Fixpoint mem_alter (f : lock_state → lock_state) (l : thin_ptr) (n : nat) (σ : state') : state' :=
  match n with
  | O => σ
  | S n => alter (λ p, (f p.1, p.2)) l (mem_alter f (l +ₗ 1) n σ)
  end.
```

**`mem_write`** — write bytes to a range *(lang/lang.v:665)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L227)
```coq
Fixpoint mem_write (l : thin_ptr) (bs : list abyte) (σ : state') : state' :=
  match bs with
  | [] => σ
  | b :: bs => <[l:=(RSt 0, b)]>(mem_write (l +ₗ 1) bs σ)
  end.
```

**`discr_test`** *(lang/lang.v:677)*
```coq
Definition discr_test (lo hi : Z) : expr :=
  Case (BinOp LeOp (MLit (VInt lo)) (Var "z"))
    [MLit (VBool false); BinOp LeOp (Var "z") (MLit (VInt (hi - 1)))].
```

**`discr_expr`** — the expression that `GetDiscr` unfolds to: reads along the discriminator tree, each at the in-bounds offset of its branch *(lang/lang.v:681)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L106)
```coq
Fixpoint discr_expr (d : discr) (l : thin_ptr) : expr :=
  match d with
  | DKnown t => MLit (VInt t)
  | DInvalid => Case (MLit (VInt (-1))) []
  | DBranch offset it fb ch =>
      App (Rec BAnon [BNamed "z"]
        ((fix go ch := match ch with
          | [] => discr_expr fb l
          | ((lo, hi), c) :: ch => Case (discr_test lo hi) [go ch; discr_expr c l]
          end) ch))
        [Load Na1Ord (MInt it) (BinOp OffsetInbOp (MLit (VPtr l)) (MLit (VInt (Z.of_nat offset))))]
  end.
```

### Adequacy

**`lrust_adequacy`** — a WP proof gives safety (no stuck threads) of the program *(lang/adequacy.v:37)*
```coq
Definition lrust_adequacy Σ `{!lrustGpreS Σ} e φ k :
  (∀ `{!lrustGS Σ}, £k -∗ time_ctx -∗ WP e {{ v, ⌜φ v⌝ }}) →
  adequate NotStuck e (State ∅ false ∅ ∅) (λ v _, φ v).
```

**`aborted_cfg`** — a configuration with a thread at `Abort` (MiniRust's `Abort` intrinsic) *(lang/adequacy.v:75)* [(MiniRust link, intrinsics.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/intrinsics.md?plain=1#L108)
```coq
Definition aborted_cfg (t : list lang.expr) : Prop := ∃ K, fill K Abort ∈ t.
```

**`machine_step`** — the machine: the steps of the thread pool, none from an aborted configuration (aborting stops the machine) *(lang/adequacy.v:77)* [(MiniRust link, machine.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/machine.md?plain=1#L197)
```coq
Definition machine_step (ρ1 ρ2 : cfg lrust_lang) : Prop :=
  ¬ aborted_cfg ρ1.1 ∧ erased_step ρ1 ρ2.
```

### Translation to MiniRust

The MiniRust program that a VerusBelt program stands for (no part of it is mechanized). **Locals.** A local whose address is taken, or that is borrowed or written through a place, is a box: an allocation made by `storage_live n a` (MiniRust's `StorageLive`, at the size and alignment of the type of the local) and freed by `storage_dead n a p` (`StorageDead`); the variable holds the pointer, and the places of the typing rules are rooted at it (the local step `PLocal` of the place contexts, the unchecked dereference of the pointer value). Zero-sized locals have no storage. **Value variables.** A let-bound value (`let: x := e in …`) is a MiniRust local that is written once and read as an operand (`Operand::Copy`/`Move` of the local): each use of a value variable stands for a typed load of the local at its MiniRust type, which runs `check_value` in the current heap. VerusBelt does not reload: the substituted value is the stored one, checked where it is produced (the typed loads, the transmutations, the byte copies and the constructions of wide pointers run `check_value`, `head_step`), not again at each use (see `design_docs/minirust-audit.md`, B1, for the validity of safe pointers). **Operators.** `UnOp`, `BinOp` with the MiniRust operators (`un_op_eval`, `bin_op_eval`) are `ValueExpr::UnOp`/`BinOp` on operands; `MkTuple` is `ValueExpr::Tuple`, `MkVariant` is `ValueExpr::Variant`, `MkUnion` is `ValueExpr::Union`. `NdInt`, `MultOp`, value-level `Proj`/`VariantTag`/`VariantData` and `OffsetOp` on untyped values have no MiniRust counterpart (they are helpers of the typing: index arithmetic, projections of values that MiniRust reads through places). **Places and accesses.** The place of a typing rule (`pctx_place`) is evaluated to its address or its pointer and MiniRust's flag `place.aligned` (`pe_place_a`, `pe_place_p`): the flag is computed at each dereference from the layout of the referent (`PEPtr`, `pe_aligned`: `AlignedOp` of the address and the alignment, MiniRust's `compute_align` of the metadata) and kept by the projections; the dereferences of boxes (`POwn`), references and raw pointers are checked, while the root of a local (the local step `PLocal` of the place contexts, `PEDeref _ None`, `PEAt` for a sized local: MiniRust's `Local`) is aligned. An access uses the checked address (`pe_addr`: stuck if the place is not aligned, MiniRust's `if !place.aligned { throw_ub!(…) }` of `place_load`, `place_store` and `GetDiscriminant`), and so does the load of a pointer stored in memory (`Load {source}`); `AddrOf` takes the pointer and ignores the flag (`pe_ptr`). `Load`/`Store` at `mty` are then MiniRust's `typed_load`/`typed_store` at the type (their own alignment check holds); a field or element projection is MiniRust's pointer arithmetic (`+ₗ`); `GetDiscr` is `GetDiscriminant`. An index place (`b[i]`: a slice step at a path, `VariableLength p`) evaluates its path in the place program (`px_cnt`, `px_expr`), as MiniRust's `Index` place evaluates its index operand; the path is closed (`px_closed`). **Calls.** `App` of a closure with values is MiniRust's `Call`: the arguments are the values of the operands (loaded at the caller types), stored into the argument locals of the callee at the caller types (which resets padding), and the result is copied back into the return place. VerusBelt substitutes the values (`BetaS`); the composite rules `type_arg_local` (the callee's argument local: `storage_live` and the store of the argument) and `type_letcall_place` (the caller: the load of the argument from a place, the call, the store of the result into a place) type the loads and stores of the calling convention explicitly, and the callee's return local is an ordinary local, loaded at the return. The deinitialization of the caller's return place before the call (`prepare_for_inplace_passing`) is unobservable, since the callee cannot reach the return place before it returns (there are no `InPlace` arguments). No ABI check. **Control flow.** `Case` on an integer in `[0, n)` and `If` are `Switch`; `Case` has no fallback (an integer outside the range is stuck), so a `Switch` with an `otherwise` target is translated with comparisons. `Abort` is the `Abort` intrinsic.

**`storage_live`** — MiniRust's `StorageLive` of an allocation-backed local: the allocation of its storage *(lang/lib/storage.v:18)* [(MiniRust link, statements.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/statements.md?plain=1#L165)
```coq
Definition storage_live (n a : nat) : expr := Alloc #n #a.
```

**`storage_dead`** — MiniRust's `StorageDead`: the deallocation of its storage *(lang/lib/storage.v:19)*
```coq
Definition storage_dead (n a : nat) (e : expr) : expr := (delete [ #n; #a; e])%E.
```

### Definitions used by the statements

Definitions that the statements above refer to, in full (the interface closure, `tools/interface/closure_check.py`).

**`FValue`** — Fancy values *(lang/fvalue.v:23)*
```coq
Inductive FValue : Set :=
| FVInt (z : Z)
| FVBool (b : bool)
| FVPtr (l : thin_ptr)
| FVWPtr (l : thin_ptr) (m : ptr_vmeta)
| FVTuple (fvs : list FValue)
| FVVariant (tag : Z) (data : FValue)
| FVCell (g : positive)
(** A union: its fancy chunks [fcs] (the chunks of its fancy bytes, byte-cells included), and
    its _cell entries_ [ces]: the field index and the fancy value of each valid entry whose
    value embeds cells ([design_docs/union-cells-and-byte-prophecies.md], §3.1). *)
| FVUnion (fcs : list (list (positive + AbstractByte))) (ces : list (nat * FValue))
(** A trait object ([design_docs/vtables.md], §4): the fancy value [fv] of its concrete value,
    tagged with the metadata of its pointers (the vtable pointer [vtable] and the MiniRust type [m]
    of the concrete value), so that the fancy value of a trait object determines its metadata.
    It has no representation as such ([frepr]): the bytes of a trait object are those of [fv],
    and the pointers to it relate their bytes to [fv] ([fv_top]). *)
| FVDyn (vtable : thin_ptr) (m : mty) (fv : FValue).
```

**`If`** — the conditional expression: a `Case` on a boolean *(lang/lang.v:1425)*
```coq
Notation If e0 e1 e2 := (Case e0 (@cons expr e2 (@cons expr e1 (@nil expr))))
  (only parsing).
```

**`Let`** — `let x := e1 in e2`, as the application of a lambda *(lang/lang.v:1419)*
```coq
Notation Let x e1 e2 := (App (Lam [x] e2) [e1]) (only parsing).
```

**`PTR_ALIGN`** — the alignment of pointers (sealed) *(lang/minirust.v:149)* [(MiniRust link, target.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/prelude/target.md?plain=1#L12)
```coq
Definition PTR_ALIGN : nat := PTR_ALIGN_aux.(unseal).
```

**`TCHForall`** — a predicate holds at every element of a heterogeneous list (type class form) *(util/fancy_lists.v:543)*
```coq
Inductive TCHForall (Φ: ∀X, F X → Prop) : ∀{Xl}, hlist F Xl → Prop :=
| TCHForall_nil: TCHForall Φ +[]
| TCHForall_cons {X Xl} (x: _ X) (xl: _ Xl) :
    Φ _ x → TCHForall Φ xl → TCHForall Φ (x +:: xl).
```

**`align_up`** — `n` rounded up to a multiple of `a` (if `a ≠ 0`; libspecr's `Size::align_to`, by `Int::next_multiple_of`) *(lang/minirust.v:2780)* [(libspecr link, size.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/size.rs?plain=1#L72-L76) [(libspecr link, func.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/int/func.rs?plain=1#L41-L47)
```coq
Definition align_up (n a : nat) : nat :=
  if decide (a = 0%nat) then n else (n + (a - n `mod` a) `mod` a)%nat.
```

**`big_sepHL_1`** — the separating conjunction over two heterogeneous lists of the same index list *(util/fancy_lists.v:752)*
```coq
Fixpoint big_sepHL_1 {F G: A → Type} {Xl} (Φ: ∀X, F X → G X → PROP)
    (xl: hlist F Xl) (yl: plist G Xl) : PROP :=
  match xl, yl with
  | +[], _ => True
  | x +:: xl', y -:: yl' => Φ _ x y ∗ big_sepHL_1 Φ xl' yl'
  end%I.
```

**`big_sepL`** — the separating conjunction over a list *(util/basic.v:59)*
```coq
Notation big_sepL := (big_opL bi_sep) (only parsing).
```

**`byte_of`** — The integer of a byte, ignoring its provenance *(lang/minirust.v:1658)* [(MiniRust link, interface.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/interface.md?plain=1#L36)
```coq
Definition byte_of (b : AbstractByte) : option Z :=
  match b with Init z _ => if bool_decide (0 ≤ z < 256) then Some z else None | _ => None end.
```

**`byte_provenance`** — The provenance fragment of a byte *(lang/minirust.v:1695)* [(MiniRust link, interface.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/interface.md?plain=1#L43)
```coq
Definition byte_provenance (ab : AbstractByte) : option provenance_frag :=
  match ab with Init _ p => p | Uninit => None end.
```

**`c_align`** — the `repr(C)` alignment: the least common multiple of the field alignments *(lang/minirust.v:2808)*
```coq
Definition c_align (ms : list mty) : nat := foldr (λ m a, Nat.lcm (mty_align m) a) 1%nat ms.
```

**`c_end`** — the `repr(C)` size of the fields from offset `o` (before the final rounding) *(lang/minirust.v:2803)*
```coq
Fixpoint c_end (o : nat) (ms : list mty) : nat :=
  match ms with
  | [] => o
  | m :: ms => c_end (align_up o (mty_align m) + mty_size m) ms
  end.
```

**`c_hlayout`** — the `repr(C)` struct layout of a list of field types *(lang/minirust.v:3093)*
```coq
Definition c_hlayout (ms : list mty) : struct_layout := SL (c_offsets 0 ms) (c_end 0 ms) (c_align ms).
```

**`c_offsets`** — The `repr(C)` layout: the fields in order, each at the next offset that is a multiple of its alignment; the alignment is the least common multiple of those … *(lang/minirust.v:2798)*
```coq
Fixpoint c_offsets (o : nat) (ms : list mty) : list nat :=
  match ms with
  | [] => []
  | m :: ms => align_up o (mty_align m) :: c_offsets (align_up o (mty_align m) + mty_size m) ms
  end.
```

**`c_union_size`** — The `repr(C)` union layout: every field at offset 0, the alignment of `c_layout`, the size of the largest field rounded up to it, and a single chunk … *(lang/minirust.v:3815)*
```coq
Definition c_union_size (ms : list mty) : nat := align_up (list_max (mty_size <$> ms)) (c_align ms).
```

**`cell_sm`** — The metadata of a cell  A cell (`PCell<T>`, MiniRust's `UnsafeCell<T>`, `#`repr(transparent)``) has the layout of its contents, but every byte of it is a … *(lang/minirust.v:4131)*
```coq
Definition cell_sm (m : mty) : sized_meta :=
  SM (mty_erase m) [(0%nat, mty_size m)] (PBAny (mty_size m)).
```

**`decode_bool`** — the decoding of a boolean from bytes *(lang/minirust.v:1675)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L54)
```coq
Definition decode_bool bs : option bool :=
  match bs with
  | [b] => z ← byte_of b;
           if bool_decide (z = 0) then Some false
           else if bool_decide (z = 1) then Some true else None
  | _ => None
  end.
```

**`decode_discr`** — the value of a discriminant read from bytes *(lang/minirust.v:1763)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L361)
```coq
Definition decode_discr (d : discr) bs : option Z := discr_eval (bytes_reader bs) d.
```

**`decode_int`** — the decoding of an integer of type `it` from bytes *(lang/minirust.v:1664)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L75) [(libspecr link, endianness.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/endianness.rs?plain=1#L14-L31)
```coq
Definition decode_int (it : IntType) bs : option Z :=
  if decide (length bs = int_size it) then
    ds ← mapM byte_of bs;
    let u := le_value ds in
    let z := if int_signed it && bool_decide (int_modulus it / 2 ≤ u)
             then u - int_modulus it else u in
    if decide (int_in_range it z) then Some z else None
  else None.
```

**`discr_ok_pb`** — The discriminator gives each variant from its tagger and its payload *(lang/minirust.v:1272)*
```coq
Definition discr_ok_pb (vars : list (pbytes * nat * tagger)) (d : discr) : Prop :=
  Forall2 (λ i v, discr_eval_r (variant_reader_pb v) d = Some (Z.of_nat i))
    (seq 0 (length vars)) vars.
```

**`discr_reads`** — The reads of all the branches of a discriminator (on any path) *(lang/minirust.v:754)*
```coq
Fixpoint discr_reads (d : discr) : list (nat * IntType) :=
  match d with
  | DBranch offset it fb ch =>
      (offset, it) :: discr_reads fb ++
      (fix go ch := match ch with [] => [] | (_, c) :: ch => discr_reads c ++ go ch end) ch
  | _ => []
  end.
```

**`discr_uniform_pb`** — every variant's possible bytes give the discriminant of the variant *(lang/minirust.v:1066)*
```coq
Definition discr_uniform_pb (vars : list (pbytes * nat * tagger)) (sz : nat) (d : discr) : Prop :=
  discr_uniform_pbb vars sz d.
```

**`el_mty`** — the MiniRust type of an enum of a given layout and variant types *(lang/minirust.v:3175)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L69)
```coq
Definition el_mty (EL : enum_layout) (ms : list mty) : mty :=
  MEnum (zip_with (λ m v, (m, v.1, v.2)) ms EL.(el_vars)) EL.(el_discr) EL.(el_size)
    EL.(el_align).
```

**`el_vars_pb`** — Discriminators checked against possible bytes  `discr_valid EL pbs`: the discriminator of `EL` is uniform and gives each variant (as `discr_uniform` and … *(lang/minirust.v:3394)*
```coq
Definition el_vars_pb (EL : enum_layout) (pbs : list pbytes) : list (pbytes * nat * tagger) :=
  zip_with (λ p v, (p, v.1, v.2)) pbs EL.(el_vars).
```

**`encode_bool`** — Booleans *(lang/minirust.v:1674)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L62)
```coq
Definition encode_bool (b : bool) : list (AbstractByte) := [Init (if b then 1 else 0) None].
```

**`encode_int`** — the encoding of an integer of type `it` as bytes (little endian) *(lang/minirust.v:1661)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L81) [(libspecr link, endianness.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/endianness.rs?plain=1#L33-L74)
```coq
Definition encode_int (it : IntType) (z : Z) : list (AbstractByte) :=
  (λ d, Init d None) <$> le_digits (int_size it) (z `mod` int_modulus it).
```

**`enum_align_ok`** — the alignment conditions of an enum layout (MiniRust's `check_aligned` only checks that the size is a multiple of the alignment; it does not check the alignment of fields) *(lang/minirust.v:1307)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L62)
```coq
Definition enum_align_ok (vars : list (mty * nat * tagger)) (d : discr) (sz al : nat) : Prop :=
  is_pow2 al ∧ Nat.divide al sz ∧
  Forall (λ v, Nat.divide (mty_align v.1.1) v.1.2 ∧ Nat.divide (mty_align v.1.1) al ∧
    Forall (λ e, int_aligned e.1.1 e.1.2 al) v.2) vars ∧
  Forall (λ r, int_aligned r.1 r.2 al) (discr_reads d).
```

**`enum_layout_ok`** — The layout conditions of an enum (not recursive) *(lang/minirust.v:1285)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L215)
```coq
Definition enum_layout_ok (vars : list (mty * nat * tagger)) (d : discr) (sz : nat) : Prop :=
  Forall (λ v, v.1.2 + mty_size v.1.1 ≤ sz ∧ tagger_wf v.2 v.1.2 (mty_size v.1.1) sz)%nat vars ∧
  discr_uniform vars sz d ∧ discr_ok vars d.
```

**`enum_tag`** — A one-byte tag for up to 256 variants *(lang/minirust.v:3184)*
```coq
Definition enum_tag (n : nat) : IntType :=
  IntTy false (if decide (n ≤ 256)%nat then 1%nat else n).
```

**`fields_disjoint`** — Layout well-formedness  Fields and variant payloads lie within the type's size, the fields of a tuple do not overlap, and the tagger entries of a variant … *(lang/minirust.v:1207)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L151-L162)
```coq
Definition fields_disjoint (fs : list (nat * mty)) : Prop :=
  ∀ i j o1 m1 o2 m2, i ≠ j → fs !! i = Some (o1, m1) → fs !! j = Some (o2, m2) →
    (o1 + mty_size m1 ≤ o2 ∨ o2 + mty_size m2 ≤ o1)%nat.
```

**`fill_fields`** — Write the field encodings `ins` (offset, bytes) over `base` *(lang/minirust.v:1752)*
```coq
Definition fill_fields {A} (ins : list (nat * list A)) (base : list A) : list A :=
  foldr (λ p acc, list_inserts p.1 p.2 acc) base ins.
```

**`hcmap`** — the list of the images of the elements of a heterogeneous list *(util/fancy_lists.v:41)*
```coq
Fixpoint hcmap {Y} (f: ∀X, F X → Y) {Xl} (xl: hlist F Xl)
  : list Y :=
  match xl with +[] => [] | x +:: xl' => f _ x :: hcmap f xl' end.
```

**`HForall`** — every element of a heterogeneous list satisfies `Φ` *(util/fancy_lists.v:535)*
```coq
Inductive HForall (Φ: ∀X, F X → Prop) : ∀{Xl}, hlist F Xl → Prop :=
| HForall_nil: HForall Φ +[]
| HForall_cons {X Xl} (x: _ X) (xl: _ Xl) :
    Φ _ x → HForall Φ xl → HForall Φ (x +:: xl).
```

**`hl_full_align`** — the alignment of a struct layout with a tail of alignment `ta` *(lang/minirust.v:3075)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L218)
```coq
Definition hl_full_align (H : struct_layout) (ta : nat) : nat := Nat.lcm H.(sl_align) ta.
```

**`hsum`** — the sum of the images of the elements of a heterogeneous list *(util/fancy_lists.v:61)*
```coq
Fixpoint hsum (f: ∀X, F X → nat) {Xl} (xl: hlist F Xl) : nat :=
  match xl with +[] => 0 | x +:: xl' => f _ x + hsum f xl' end.
```

**`int_align`** — The alignment of an integer type: its size if it is a power of two (as for every MiniRust integer type), else 1 *(lang/minirust.v:180)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L139)
```coq
Definition int_align (it : IntType) : nat :=
  if is_pow2b (int_size it) then int_size it else 1%nat.
```

**`int_modulus`** — `2 ^ (8 * int_size it)` *(lang/minirust.v:198)*
```coq
Definition int_modulus (it : IntType) : Z := 256 ^ (Z.of_nat (int_size it)).
```

**`int_un_op`** — MiniRust's `IntUnOp` *(lang/minirust_ops.v:259)* [(MiniRust link, syntax.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/syntax.md?plain=1#L97)
```coq
Inductive int_un_op : Set := INeg | IBitNot | ICountOnes.
```

**`le_digits`** — Integers (MiniRust only fixes the endianness, `Target::ENDIANNESS`; the encoding is libspecr's `Endianness::encode`) *(lang/minirust.v:1652)* [(MiniRust link, target.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/prelude/target.md?plain=1#L18-L19) [(libspecr link, endianness.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/endianness.rs?plain=1#L33-L74)
```coq
Fixpoint le_digits (n : nat) (u : Z) : list Z :=
  match n with O => [] | S n => u `mod` 256 :: le_digits n (u `div` 256) end.
```

**`le_value`** — the value of a list of little-endian digits (MiniRust only fixes the endianness, `Target::ENDIANNESS`; the decoding is libspecr's `Endianness::decode`) *(lang/minirust.v:1654)* [(MiniRust link, target.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/prelude/target.md?plain=1#L18-L19) [(libspecr link, endianness.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/endianness.rs?plain=1#L14-L31)
```coq
Fixpoint le_value (ds : list Z) : Z :=
  match ds with [] => 0 | d :: ds => d + 256 * le_value ds end.
```

**`lm_align`** — The alignment of a metadata; it does not depend on the value, also for an unsized type *(lang/minirust.v:4043)*
```coq
Fixpoint lm_align (lm : layout_meta) : nat :=
  match lm with
  | LMSized sm => mty_align sm.(sm_mty) | LMSlice em => mty_align em.(sm_mty)
  | LMTail H _ tm => hl_full_align H (lm_align tm)
  | LMInvalid _ | LMDyn _ => 1
  end.
```

**`lm_cells`** — the cell region of a layout metadata *(lang/minirust.v:4059)*
```coq
Definition lm_cells (lm : layout_meta) : cell_region :=
  match lm with LMSized sm => sm.(sm_cells) | _ => [] end.
```

**`lm_mty`** — the MiniRust type of a layout metadata *(lang/minirust.v:4050)*
```coq
Definition lm_mty (lm : layout_meta) : mty :=
  match lm with
  | LMSized sm => sm.(sm_mty) | LMSlice em => never_mty (mty_align em.(sm_mty))
  | LMTail H _ tm => never_mty (hl_full_align H (lm_align tm))
  | LMInvalid _ | LMDyn _ => never_mty 1
  end.
```

**`lm_pbytes`** — the possible bytes of a layout metadata *(lang/minirust.v:4061)*
```coq
Definition lm_pbytes (lm : layout_meta) : pbytes :=
  match lm with LMSized sm => sm.(sm_pbytes) | _ => PBAny (mty_size (lm_mty lm)) end.
```

**`lm_sized`** — The metadata of a sized type *(lang/minirust.v:4064)*
```coq
Definition lm_sized (lm : layout_meta) : bool := if lm is LMSized _ then true else false.
```

**`mk_wf_lm`** — a well-formed layout metadata from its check *(lang/minirust.v:4298)*
```coq
Definition mk_wf_lm (lm : layout_meta) (H : lm_wfb lm = true) : wf_lm := lm ↾ wfb_canon H.
```

**`mk_wf_ulm`** — a well-formed unsized layout metadata from its check *(lang/minirust.v:4423)*
```coq
Definition mk_wf_ulm (lm : layout_meta) (H : ulm_wfb lm = true) : wf_ulm := lm ↾ wfb_canon H.
```

**`mty_nfields`** — The number of fields of a tuple type (the length of an array) *(lang/minirust.v:3054)*
```coq
Definition mty_nfields (m : mty) : nat := if m is MTuple fs _ _ then length fs else 0.
```

**`mty_wfb`** — Well-formedness of MiniRust types is decidable (`mty_wfb_correct`) *(lang/minirust.v:1350)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L139)
```coq
Fixpoint mty_wfb (m : mty) : bool :=
  match m with
  | MInt _ | MBool | MPtr _ => true
  | MTuple fs sz al =>
      bool_decide (fields_disjoint fs) &&
      bool_decide (Forall (λ f, f.1 + mty_size f.2 ≤ sz)%nat fs) &&
      (fix go fs := match fs with [] => true | (_, f) :: fs => mty_wfb f && go fs end) fs &&
      bool_decide (tuple_align_ok fs sz al)
  | MEnum vars d sz al =>
      bool_decide (enum_layout_ok vars d sz) &&
      (fix go vars := match vars with [] => true | (vm, _, _) :: vars => mty_wfb vm && go vars end) vars &&
      bool_decide (enum_align_ok vars d sz al)
  | MUnion fs chs sz al =>
      bool_decide (union_layout_ok fs chs sz) &&
      (fix go fs := match fs with [] => true | (_, f) :: fs => mty_wfb f && go fs end) fs &&
      bool_decide (tuple_align_ok fs sz al)
  end.
```

**`never_size`** — the size of the never type (sealed) *(lang/minirust.v:3925)*
```coq
Definition never_size : nat := never_size_aux.(unseal).
```

**`pad_mty`** — The metadata of uninitialized memory  `uninit_meta lm` is the metadata of uninitialized memory of the layout of `lm` (`MaybeUninit`, the type `uninit lm` of … *(lang/minirust.v:4082)*
```coq
Definition pad_mty (m : mty) : mty := MTuple [] (mty_size m) (mty_align m).
```

**`pad_sm`** — the sized metadata of padding bytes of a MiniRust type *(lang/minirust.v:4319)*
```coq
Definition pad_sm (m : mty) : sized_meta := SM (pad_mty m) [] (PBAny (mty_size m)).
```

**`papp`** — the concatenation of two lists of values *(util/fancy_lists.v:160)*
```coq
Fixpoint papp {Xl Yl} (xl: plist Xl) (yl: plist Yl) :
  plist (Xl ++ Yl) :=
  match Xl, xl with [], _ => yl | _::_, x -:: xl' => x -:: papp xl' yl end.
```

**`pb_size`** — the size of a possible-bytes description *(lang/minirust.v:897)*
```coq
Definition pb_size (p : pbytes) : nat :=
  match p with
  | PBAny n => n
  | PBInt it _ _ => int_size it
  | PBBool => 1
  | PBPtr => PTR_SIZE
  | PBTuple _ sz | PBEnum _ _ sz => sz
  end.
```

**`place_addr`** — The address of a place as a pointer value: the value of the address `e`, after one step *(lang/lang.v:1437)*
```coq
Notation place_addr e := (Let (BNamed "_v") e (Var "_v")) (only parsing).
```

**`plistc_to_vec`** — the vector of a constant list of values *(util/fancy_lists.v:388)*
```coq
Fixpoint plistc_to_vec {A B} {Xl: list A} (xl: plistc B Xl) : vec B (length Xl) :=
  match Xl, xl with [], _ => [#] | _::_, x -:: xl' => x ::: plistc_to_vec xl' end.
```

**`pmap`** — the map of a function over a list of values *(util/fancy_lists.v:238)*
```coq
Fixpoint pmap {A} {F G: A → Type} (f: ∀X, F X → G X) {Xl} : plist F Xl → plist G Xl :=
  match Xl with [] => id | _::_ => λ '(x -:: xl'), f _ x -:: pmap f xl' end.
```

**`psepl`** — the left part of a list of values of a concatenated index list *(util/fancy_lists.v:164)*
```coq
Fixpoint psepl {Xl Yl} (xl: plist (Xl ++ Yl)) : plist Xl :=
  match Xl, xl with [], _ => -[] | _::_, x -:: xl' => x -:: psepl xl' end.
```

**`psepr`** — the right part of a list of values of a concatenated index list *(util/fancy_lists.v:166)*
```coq
Fixpoint psepr {Xl Yl} (xl: plist (Xl ++ Yl)) : plist Yl :=
  match Xl, xl with [], _ => xl | _::_, _ -:: xl' => psepr xl' end.
```

**`psum`** — the sum of the types of a list *(util/fancy_lists.v:430)*
```coq
Fixpoint psum (Xl: list A) : Type :=
  match Xl with [] => ∅ | X :: Xl' => F X + psum Xl' end.
```

**`pzip_with`** — the pointwise combination of two lists of values *(util/fancy_lists.v:282)*
```coq
Fixpoint pzip_with {A} {F G H: A → Type} {Xl} (f: ∀X, F X → G X → H X)
  (xl: plist F Xl) (yl: plist G Xl) : plist H Xl :=
  match Xl, xl, yl with
  | [], _, _ => -[]
  | _::_, x -:: xl', y -:: yl' => f _ x y -:: pzip_with f xl' yl'
  end.
```

**`ranges_disjoint`** — The ranges `(offset, length)` do not overlap *(lang/minirust.v:1236)*
```coq
Definition ranges_disjoint (rs : list (nat * nat)) : Prop :=
  ∀ i j o1 n1 o2 n2, i ≠ j → rs !! i = Some (o1, n1) → rs !! j = Some (o2, n2) →
    (o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1)%nat.
```

**`ranges_sub`** — The ranges `rs` lie in the ranges `rs'` *(lang/minirust.v:3639)*
```coq
Definition ranges_sub (rs rs' : list (nat * nat)) : Prop :=
  Forall (λ r, Forall (in_ranges rs') (seq r.1 r.2)) rs.
```

**`reg_wf`** — The registry gives each group `g` the _canonical_ byte-cells: one per byte of its type, each labelled `g` (so the labels of fancy bytes are determined by … *(lang/fvalue.v:442)*
```coq
Definition reg_wf R : Prop :=
  ∀ g m cs, R !! g = Some (m, cs) → cs = replicate (mty_size m) g ∧ ∀ a, m ≠ never_mty a.
```

**`seq_discr`** — the discriminant of `n` variants numbered in order *(lang/minirust.v:3186)*
```coq
Definition seq_discr (n : nat) : discr :=
  DBranch 0 (enum_tag n) DInvalid
    ((λ i, ((Z.of_nat i, (Z.of_nat i + 1)%Z), DKnown (Z.of_nat i))) <$> seq 0 n).
```

**`shift_ranges`** — a list of byte ranges shifted by `o` *(lang/minirust.v:3636)*
```coq
Definition shift_ranges (o : nat) (rs : list (nat * nat)) : list (nat * nat) :=
  (λ r, (o + r.1, r.2)%nat) <$> rs.
```

**`sl_hwf`** — the well-formedness of a struct layout for its field types *(lang/minirust.v:3086)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L150)
```coq
Definition sl_hwf (H : struct_layout) (ms : list mty) : Prop :=
  length H.(sl_offsets) = length ms ∧
  mty_wf (MTuple (zip H.(sl_offsets) ms) (align_up H.(sl_size) H.(sl_align)) H.(sl_align)) ∧
  Forall (λ f, f.1 + mty_size f.2 ≤ H.(sl_size))%nat (zip H.(sl_offsets) ms).
```

**`struct_lay`** — The effective layout of a struct: `L` if it is well formed, else `c_layout ms` *(lang/minirust.v:2903)*
```coq
Definition struct_lay (L : struct_layout) (ms : list mty) : struct_layout :=
  if decide (sl_wf L ms) then L else c_layout ms.
```

**`stuck_term`** — a stuck expression *(lang/lang.v:640)*
```coq
Notation stuck_term := (App (MLit (VInt 0)) []).
```

**`subst_l`** — the substitution of a list of expressions for a list of binders *(lang/lang.v:309)*
```coq
Fixpoint subst_l (xl : list binder) (esl : list expr) (e : expr) : option expr :=
  match xl, esl with
  | [], [] => Some e
  | x::xl, es::esl => subst' x es <$> subst_l xl esl e
  | _, _ => None
  end.
```

**`subst_v`** — the substitution of a vector of values for a list of binders *(lang/lang.v:317)*
```coq
Definition subst_v (xl : list binder) (vsl : vec val (length xl))
                   (e : expr) : expr :=
  Vector.fold_right2 (λ b, subst' b ∘ of_val) e _ (list_to_vec xl) vsl.
```

**`tagged_align`** — the alignment of the tagged variants of an enum *(lang/minirust.v:3196)*
```coq
Definition tagged_align (ms : list mty) : nat :=
  Nat.lcm (int_align (enum_tag (length ms))) (c_align ms).
```

**`tagged_offset`** — The tagged layout (`repr(C, u8)`-like): the tag at offset 0, the payloads after it, at the tag size rounded up to the alignment of every payload … *(lang/minirust.v:3194)*
```coq
Definition tagged_offset (ms : list mty) : nat :=
  align_up (int_size (enum_tag (length ms))) (c_align ms).
```

**`tagger`** — The integers that a tagger writes to mark a variant (MiniRust's `Variant.tagger`): offset, type and value *(lang/minirust.v:389)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L108)
```coq
Definition tagger : Set := list (nat * IntType * Z).
```

**`tuple_align_ok`** — the alignment conditions of a tuple of fields at offsets (MiniRust's `check_aligned` only checks that the size is a multiple of the alignment; it does not check the alignment of fields) *(lang/minirust.v:1297)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L62)
```coq
Definition tuple_align_ok (fs : list (nat * mty)) (sz al : nat) : Prop :=
  is_pow2 al ∧ Nat.divide al sz ∧ fields_aligned fs al.
```

**`ul_mty`** — the MiniRust type of a union of a given layout and field types *(lang/minirust.v:3802)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L54)
```coq
Definition ul_mty (UL : union_layout) (ms : list mty) : mty :=
  MUnion (zip UL.(ul_offsets) ms) UL.(ul_chunks) UL.(ul_size) UL.(ul_align).
```

**`ulm_sz`** — The metadata of `n` uninitialized bytes aligned to `a` (`uninit_align`) *(lang/minirust.v:4475)*
```coq
Definition ulm_sz (n a : nat) : wf_ulm :=
  mk_wf_ulm (LMSized (SM (MTuple [] n (uninit_align n a)) [] (PBAny n))) (ulm_sz_wfb n a).
```

**`unitV`** — The unit value: the result of the instructions without a result *(lang/lang.v:638)* [(MiniRust link, intrinsics.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/intrinsics.md?plain=1#L20)
```coq
Notation unitV := (VTuple []) (only parsing).
```

**`wf_ulm`** — the well-formed unsized layout metadata *(lang/minirust.v:4421)*
```coq
Definition wf_ulm : Type := { lm : layout_meta | ulm_wfb lm = true }.
```

**`write_tagger`** — Write the integers of a tagger over `base` *(lang/minirust.v:1756)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L382)
```coq
Definition write_tagger (tg : tagger) base :=
  fill_fields ((λ e, (e.1.1, encode_int e.1.2 e.2)) <$> tg) base.
```

**`xsum`** — the sum of the types of a list, as an inductive *(util/fancy_lists.v:497)*
```coq
Inductive xsum (Xl: list A) := xinj i : F (Xl !!ₗ i) → xsum Xl.
```

**`discr_eval`** — Running a discriminator with a reader `rd` of the integers at given offsets *(lang/minirust.v:741)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L361)
```coq
Fixpoint discr_eval (rd : nat → IntType → option Z) (d : discr) : option Z :=
  match d with
  | DKnown t => Some t
  | DInvalid => None
  | DBranch offset it fb ch =>
      z ← rd offset it;
      (fix go ch := match ch with
        | [] => discr_eval rd fb
        | ((lo, hi), c) :: ch => if decide (lo ≤ z < hi) then discr_eval rd c else go ch
        end) ch
  end.
```

**`discr_eval_r`** — Running a discriminator with a reader of ranges of integers: a branch goes to the child that `vr_pick` gives *(lang/minirust.v:1137)*
```coq
Fixpoint discr_eval_r (rd : nat → IntType → option (Z * Z)) (d : discr) : option Z :=
  match d with
  | DKnown t => Some t
  | DInvalid => None
  | DBranch offset it fb ch =>
      '(lo, hi) ← rd offset it;
      (fix go ch := match ch with
        | [] => discr_eval_r rd fb
        | ((clo, chi), c) :: ch =>
            if decide (hi ≤ clo ∨ chi ≤ lo) then go ch
            else if decide (clo ≤ lo ∧ hi ≤ chi) then discr_eval_r rd c else None
        end) ch
  end.
```

**`discr_ok`** — the discriminant of an enum layout reads the tag of every variant *(lang/minirust.v:1281)*
```coq
Definition discr_ok (vars : list (mty * nat * tagger)) (d : discr) : Prop :=
  discr_ok_pb (vars_pb vars) d.
```

**`discr_uniform`** — every value of every variant gives the discriminant of the variant *(lang/minirust.v:1279)*
```coq
Definition discr_uniform (vars : list (mty * nat * tagger)) (sz : nat) (d : discr) : Prop :=
  discr_uniform_pb (vars_pb vars) sz d.
```

**`discr_uniform_pbb`** — Every read of every branch of the discriminator has a positive size, is within the size and is uniform for every variant *(lang/minirust.v:1058)*
```coq
Fixpoint discr_uniform_pbb (vars : list (pbytes * nat * tagger)) (sz : nat) (d : discr) : bool :=
  match d with
  | DBranch offset it fb ch =>
      bool_decide (0 < int_size it)%nat && bool_decide (offset + int_size it ≤ sz)%nat &&
      bool_decide (Forall (read_uniform_pb offset it fb ch) vars) && discr_uniform_pbb vars sz fb &&
      (fix go ch := match ch with [] => true | (_, c) :: ch => discr_uniform_pbb vars sz c && go ch end) ch
  | _ => true
  end.
```

**`fchunks`** — The chunks of a list of (fancy) bytes: the slices at the chunk ranges *(lang/fvalue.v:247)*
```coq
Definition fchunks {A} (chs : list (nat * nat)) (bs : list A) : list (list A) :=
  (λ ch, list_slice ch.1 ch.2 bs) <$> chs.
```

**`fields_aligned`** — The alignment conditions of a tuple: its alignment is a power of two that divides its size, and each field is at a multiple of its alignment, which divides … *(lang/minirust.v:1295)*
```coq
Definition fields_aligned (fs : list (nat * mty)) (al : nat) : Prop :=
  Forall (λ f, Nat.divide (mty_align f.2) f.1 ∧ Nat.divide (mty_align f.2) al) fs.
```

**`frepr`** — the fancy value represented by a list of bytes and cell identifiers at a MiniRust type *(lang/fvalue.v:286)*
```coq
Inductive frepr R : mty → list (positive + AbstractByte) → FValue → Prop :=
| frepr_cell m g cs : R !! g = Some (mty_erase m, cs) → frepr R m (inl <$> cs) (FVCell g)
| frepr_plain m bs v : decode_value m bs = Some v → frepr R m (inr <$> bs) (fv_lift v)
| frepr_tuple fs sz al fbs fvs :
    length fbs = sz → length fvs = length fs →
    (∀ k f fv, fs !! k = Some f → fvs !! k = Some fv →
       frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) fv) →
    (∀ i fb, fbs !! i = Some fb → ¬ in_field fs i → is_plain fb) →
    frepr R (MTuple fs sz al) fbs (FVTuple fvs)
| frepr_enum vars d sz al fbs t vm o tg w :
    length fbs = sz →
    decode_discr d (fb_erase <$> fbs) = Some t → (0 ≤ t)%Z →
    vars !! Z.to_nat t = Some (vm, o, tg) →
    frepr R vm (list_slice o (mty_size vm) fbs) w →
    (∀ i fb, fbs !! i = Some fb → ¬ (o ≤ i < o + mty_size vm)%nat → is_plain fb) →
    reads_plain d fbs →
    frepr R (MEnum vars d sz al) fbs (FVVariant t w)
(** A union: its fancy chunks, and its cell entries [ces] as the fields [ufs] of a tuple
    (pairwise disjoint, each with cells, and whose used bytes lie in the chunks, so that a
    typed move keeps their values); the bytes outside them are plain
    ([design_docs/union-cells-and-byte-prophecies.md], §3.2). *)
| frepr_union fs chs sz al fbs ces ufs :
    length fbs = sz →
    NoDup ces.*1 →
    Forall2 (λ e f, fs !! e.1 = Some f) ces ufs →
    fields_disjoint ufs →
    (∀ j e f, ces !! j = Some e → ufs !! j = Some f →
       fv_cells e.2 ≠ [] ∧ ranges_sub (shift_ranges f.1 (mty_used f.2)) chs) →
    (∀ j e f, ces !! j = Some e → ufs !! j = Some f →
       frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) e.2) →
    (∀ i fb, fbs !! i = Some fb → ¬ in_field ufs i → is_plain fb) →
    frepr R (MUnion fs chs sz al) fbs (FVUnion (fchunks chs fbs) ces).
```

**`fv_cells`** — The groups that a fancy value embeds *(lang/fvalue.v:78)*
```coq
Fixpoint fv_cells (fv : FValue) : list positive :=
  match fv with
  | FVTuple fvs => concat (map fv_cells fvs)
  | FVVariant _ d => fv_cells d
  | FVCell g => [g]
  | FVUnion _ ces => concat (map (λ e, fv_cells e.2) ces)
  | FVDyn _ _ fv => fv_cells fv
  | _ => []
  end.
```

**`fv_fbytes`** — the bytes and cell identifiers of a fancy value at a MiniRust type *(lang/fvalue.v:1204)*
```coq
Fixpoint fv_fbytes (m : mty) (fv : FValue) {struct fv} : list (positive + AbstractByte) :=
  match fv, m with
  | FVCell g, _ => replicate (mty_size m) (inl g)
  | FVTuple fvs, MTuple fs sz _ =>
      (fix go fs fvs {struct fvs} := match fs, fvs with
        | (offset, fm) :: fs, fv :: fvs => list_inserts offset (fv_fbytes fm fv) (go fs fvs)
        | _, _ => replicate sz (inr Uninit) end) fs fvs
  | FVVariant t d, MEnum vars _ sz _ =>
      (fix pick vars n := match vars, n with
        | [], _ => replicate sz (inr Uninit)
        | (vm, o, tg) :: _, O =>
            fwrite_tagger tg (list_inserts o (fv_fbytes vm d) (replicate sz (inr Uninit)))
        | _ :: vars, S n => pick vars n end) vars (Z.to_nat t)
  | FVUnion fcs ces, MUnion fs chs sz _ =>
      fill_fields (zip chs.*1 fcs)
        ((fix go ces := match ces with
          | [] => replicate sz (inr Uninit)
          | (k, fve) :: ces =>
              match fs !! k with
              | Some (o, fm) =>
                  list_inserts o (fb_mix (fv_fbytes fm fve) (replicate (mty_size fm) Uninit)) (go ces)
              | None => go ces
              end
          end) ces)
  | _, _ => inr <$> encode_value m (default (VTuple []) (fv_unlift fv))
  end.
```

**`hlist_to_plist`** — the list of values of a heterogeneous list *(util/fancy_lists.v:197)*
```coq
Fixpoint hlist_to_plist {Xl} (xl: hlist F Xl) : plist Xl :=
  match xl with +[] => -[] | x +:: xl' => x -:: hlist_to_plist xl' end.
```

**`int_aligned`** — The alignment conditions of an enum: as for a tuple, for the payloads, the tagger entries and the reads of the discriminator (each a typed integer access) *(lang/minirust.v:1305)*
```coq
Definition int_aligned (o : nat) (it : IntType) (al : nat) : Prop :=
  Nat.divide (int_align it) o ∧ Nat.divide (int_align it) al.
```

**`is_pow2b`** — the boolean test of a power of two *(lang/minirust.v:90)* [(libspecr link, func.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/int/func.rs?plain=1#L4-L10)
```coq
Definition is_pow2b (n : nat) : bool := Nat.eqb (2 ^ Nat.log2 n) n.
```

**`na_inv_pool_name`** — the name of a pool of non-atomic invariants *(util/cancellable_na_invariants.v:15)*
```coq
Definition na_inv_pool_name := gname.
```

**`tagger_wf`** — The tagger `tg` of a variant whose payload is at `[o, o + n)`, in an enum of size `sz` *(lang/minirust.v:1266)* [(MiniRust link, well-formed.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/well-formed.md?plain=1#L232-L236)
```coq
Definition tagger_wf (tg : tagger) (o n sz : nat) : Prop :=
  Forall (λ e, e.1.1 + int_size e.1.2 ≤ sz ∧ (e.1.1 + int_size e.1.2 ≤ o ∨ o + n ≤ e.1.1) ∧
    int_in_range e.1.2 e.2)%nat tg ∧
  ranges_disjoint (tagger_ranges tg).
```

**`ulm_wfb`** — A well-formed metadata of uninitialized memory (`uninit_meta lm = lm`), packed as `wf_lm` (the index of the type `uninit_lmₛ` of uninitialized memory, … *(lang/minirust.v:4420)*
```coq
Definition ulm_wfb (lm : layout_meta) : bool := lm_wfb_nc lm && bool_decide (uninit_meta lm = lm).
```

**`uninit_align`** — The alignment of `n` uninitialized bytes aligned to `a`: `a` if it is a power of two that divides `n`, else 1 *(lang/minirust.v:4448)*
```coq
Definition uninit_align (n a : nat) : nat :=
  if is_pow2b a && Nat.eqb (n `mod` a) 0 then a else 1%nat.
```

**`variant_reader_pb`** — The abstract reader of a variant: its tagger gives exact integers, and its payload its valid reads *(lang/minirust.v:1128)*
```coq
Definition variant_reader_pb (v : pbytes * nat * tagger) (offset : nat) (it : IntType) :
    option (Z * Z) :=
  match tagger_reader v.2 offset it with
  | Some z => Some (z, z + 1)
  | None => if decide (v.1.2 ≤ offset)%nat then pb_read v.1.1 (offset - v.1.2) it else None
  end.
```

**`wfb_canon`** — the canonical proof of a boolean check *(lang/minirust.v:1566)*
```coq
Definition wfb_canon {b : bool} : b = true → b = true :=
  match b with true => λ _, eq_refl | false => λ H, H end.
```

**`Lam`** — a lambda (a non-recursive function) *(lang/lang.v:1418)*
```coq
Notation Lam xl e := (Rec BAnon xl e) (only parsing).
```

**`fb_mix`** — Fancy bytes with new plain bytes  `fb_mix fbs bs'` keeps the byte-cells of `fbs` and takes its plain bytes from `bs'` (the bytes of a value with cells after … *(lang/fvalue.v:1110)*
```coq
Definition fb_mix (fbs : list (positive + AbstractByte)) (bs' : list AbstractByte) :=
  zip_with (λ fb b, match fb with inl c => inl c | inr _ => inr b end) fbs bs'.
```

**`fv_lift`** — A value without cells *(lang/fvalue.v:66)*
```coq
Fixpoint fv_lift (v : Value) : FValue :=
  match v with
  | VInt z => FVInt z
  | VBool b => FVBool b
  | VPtr l => FVPtr l
  | VWPtr l m => FVWPtr l m
  | VTuple vs => FVTuple (map fv_lift vs)
  | VVariant t d => FVVariant t (fv_lift d)
  | VUnion cs => FVUnion (map (map inr) cs) []
  end.
```

**`fv_unlift`** — The MiniRust value of a fancy value without cells (the inverse of `fv_lift`) *(lang/fvalue.v:89)*
```coq
Fixpoint fv_unlift (fv : FValue) : option Value :=
  match fv with
  | FVInt z => Some (VInt z)
  | FVBool b => Some (VBool b)
  | FVPtr l => Some (VPtr l)
  | FVWPtr l m => Some (VWPtr l m)
  | FVTuple fvs => VTuple <$> mapM fv_unlift fvs
  | FVVariant t d => VVariant t <$> fv_unlift d
  | FVCell _ => None
  | FVUnion cs [] => VUnion <$> mapM (mapM (λ fb : positive + AbstractByte,
      match fb with inl _ => None | inr b => Some b end)) cs
  | FVUnion _ _ => None
  | FVDyn _ _ _ => None
  end.
```

**`fv_agree`** — a MiniRust value agrees with a fancy value outside its cells (a cell and a union agree with any value) *(lang/fvalue.v:190)*
```coq
Fixpoint fv_agree (m : mty) (fv : FValue) (v : Value) {struct m} : Prop :=
  match fv with
  | FVCell _ => True
  | _ =>
    match m, fv, v with
    | MTuple fs _ _, FVTuple fvs, VTuple vs =>
        length fvs = length vs ∧
        (fix go fs fvs vs := match fs, fvs, vs with
          | (_, f) :: fs, fv :: fvs, w :: vs => fv_agree f fv w ∧ go fs fvs vs
          | _, _, _ => True end) fs fvs vs
    | MEnum vars _ _ _, FVVariant t fw, VVariant t' w =>
        t = t' ∧
        (fix go vars i := match vars, i with
          | (vm, _, _) :: _, O => fv_agree vm fw w
          | _ :: vars, S i => go vars i
          | [], _ => True end) vars (Z.to_nat t)
    | MUnion _ _ _ _, _, _ => True
    | _, _, _ => fv = fv_lift v
    end
  end.
```

**`fv_top`** — The fancy value without the tag of a trait object (`FVDyn`): the pointers to a trait object relate their bytes to it *(lang/fvalue.v:124)*
```coq
Definition fv_top (fv : FValue) : FValue := if fv is FVDyn _ _ fv' then fv' else fv.
```

**`fv_tag`** — The fancy value tagged with the metadata of a trait object (`FVDyn`), unchanged for other metadata *(lang/fvalue.v:128)*
```coq
Definition fv_tag (pm : ptr_meta) (fv : FValue) : FValue :=
  if pm is PMVtable vtable m then FVDyn vtable m fv else fv.
```

**`fwrite_tagger`** — The writes of a tagger, as fancy bytes *(lang/fvalue.v:1201)*
```coq
Definition fwrite_tagger (tg : tagger) (base : list (positive + AbstractByte)) :=
  fill_fields ((λ e, (e.1.1, inr <$> encode_int e.1.2 e.2)) <$> tg) base.
```

**`in_field`** — The position `i` is in one of the fields `fs` *(lang/fvalue.v:269)*
```coq
Definition in_field (fs : list (nat * mty)) (i : nat) : Prop :=
  ∃ f, f ∈ fs ∧ (f.1 ≤ i < f.1 + mty_size f.2)%nat.
```

**`is_plain`** — the fancy byte is a plain byte (not a cell) *(lang/fvalue.v:262)*
```coq
Definition is_plain (fb : positive + AbstractByte) : Prop := ∃ b, fb = inr b.
```

**`lm_wfb_nc`** — `lm_wfb_nc lm` decides `lm_wf lm` (without the cell condition of `lm_wfb`) *(lang/minirust.v:4404)*
```coq
Fixpoint lm_wfb_nc (lm : layout_meta) : bool :=
  match lm with
  | LMSized sm | LMSlice sm => mty_wfb sm.(sm_mty)
  | LMTail H hms tm => bool_decide (sl_hwf H hms) && negb (lm_sized tm) && lm_wfb_nc tm
  | LMInvalid _ | LMDyn _ => true
  end.
```

**`lm_hasdyn`** — A metadata of a trait object or of a struct with a trait-object tail *(lang/minirust.v:4096)*
```coq
Fixpoint lm_hasdyn (lm : layout_meta) : bool :=
  match lm with LMDyn _ => true | LMTail _ _ tm => lm_hasdyn tm | _ => false end.
```

**`psum_map1`** — the map of a function at one variant of a sum value *(util/fancy_lists.v:480)*
```coq
Fixpoint psum_map1 {A} {F G: A → Type} (f: ∀ A , F A → G A) {Xl} :
   psum F Xl → psum G Xl :=
  match Xl with
  | [] => absurd
  | _::_ => sum_map (f _) (psum_map1 f)
  end.
```

**`vr_pick`** — the child of a branch of a discriminator that the integers of `[lo, hi)` go to (the fallback if none), `None` if they do not all go to the same child *(lang/minirust.v:1026)*
```coq
Fixpoint vr_pick (fb : discr) (ch : list ((Z * Z) * discr)) (lo hi : Z) : option discr :=
  match ch with
  | [] => Some fb
  | ((clo, chi), c) :: ch =>
      if decide (hi ≤ clo ∨ chi ≤ lo) then vr_pick fb ch lo hi
      else if decide (clo ≤ lo ∧ hi ≤ chi) then Some c else None
  end.
```

**`read_uniform_pb`** — The read `(offset, it)` of a branch (with fallback `fb` and children `ch`) is _uniform_ for the variant `v`: it is disjoint from its payload, or it is at a … *(lang/minirust.v:1043)*
```coq
Definition read_uniform_pb (offset : nat) (it : IntType) (fb : discr) (ch : list ((Z * Z) * discr))
    (v : pbytes * nat * tagger) : Prop :=
  (offset + int_size it ≤ v.1.2 ∨ v.1.2 + pb_size v.1.1 ≤ offset)%nat ∨
  (v.1.2 ≤ offset)%nat ∧
  match pb_read v.1.1 (offset - v.1.2) it with
  | Some (lo, hi) => is_Some (vr_pick fb ch lo hi)
  | None => False
  end.
```

**`reads_plain`** — The reads of a discriminator are on plain bytes (the discriminator of an enum reads no cell, `enum_ly_valid` in `typing/bytes_layout.v`) *(lang/fvalue.v:282)*
```coq
Definition reads_plain (d : discr) (fbs : list (positive + AbstractByte)) : Prop :=
  ∀ offset it j fb, (offset, it) ∈ discr_reads d → (offset ≤ j < offset + int_size it)%nat →
    fbs !! j = Some fb → is_plain fb.
```

**`tagger_ranges`** — The ranges of the entries of a tagger *(lang/minirust.v:1263)*
```coq
Definition tagger_ranges (tg : tagger) : list (nat * nat) := (λ e, (e.1.1, int_size e.1.2)) <$> tg.
```

**`tagger_reader`** — The reader of the integers written by a tagger *(lang/minirust.v:835)*
```coq
Fixpoint tagger_reader (tg : tagger) (offset : nat) (it : IntType) : option Z :=
  match tg with
  | [] => None
  | (o, it', z) :: tg => if decide (o = offset ∧ it' = it) then Some z else tagger_reader tg offset it
  end.
```

**`vars_pb`** — The checks of a MiniRust enum are those of the descriptions of its payloads *(lang/minirust.v:1277)*
```coq
Definition vars_pb (vars : list (mty * nat * tagger)) : list (pbytes * nat * tagger) :=
  (λ v, (mty_pbytes v.1.1, v.1.2, v.2)) <$> vars.
```

**`array_offsets`** — the offsets of the elements of an array (MiniRust computes the element offsets inline, in the linked `Array` decode) *(lang/minirust.v:3002)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L287)
```coq
Definition array_offsets (n sz : nat) : list nat := (λ i, i * sz)%nat <$> seq 0 n.
```

**`byte_le`** — the less-defined order on bytes: `Uninit` is below everything *(lang/minirust.v:256)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L652)
```coq
Definition byte_le (b1 b2 : AbstractByte) : Prop := b1 = Uninit ∨ b1 = b2.
```

**`in_range`** — an offset is in the range `(offset, length)` *(lang/minirust.v:3634)*
```coq
Definition in_range (r : nat * nat) (j : nat) : Prop := (r.1 ≤ j < r.1 + r.2)%nat.
```

**`int_hi`** — the largest integer of an integer type *(lang/minirust.v:868)*
```coq
Definition int_hi (it : IntType) : Z :=
  if int_signed it then int_modulus it / 2 else int_modulus it.
```

**`int_lo`** — the smallest integer of an integer type *(lang/minirust.v:867)*
```coq
Definition int_lo (it : IntType) : Z := if int_signed it then - (int_modulus it / 2) else 0.
```

**`is_closed`** — the expression has no free variables but `X` (computed) *(lang/lang.v:134)*
```coq
Fixpoint is_closed (X : list string) (e : expr) : bool :=
  match e with
  | Var x => bool_decide (x ∈ X)
  | NdInt | GlobalLock | GlobalUnlock | MLit _ | Abort => true
  | Rec f xl e => is_closed (f :b: xl +b+ X) e
  | BinOp _ e1 e2 | Alloc e1 e2 | Store _ _ e1 e2 | MemCopy _ _ e1 e2 =>
    is_closed X e1 && is_closed X e2
  | Free e1 e2 e3 => is_closed X e1 && is_closed X e2 && is_closed X e3
  | App e el | Case e el => is_closed X e && forallb (is_closed X) el
  | MkTuple el => forallb (is_closed X) el
  | Fork e | Load _ _ e | Proj _ e | MkVariant _ e
  | VariantTag e | VariantData e | GetDiscr _ e | MkUnion _ _ e | UnOp _ e
  | FnAlloc e | FnLoad e | VtableAlloc _ _ e => is_closed X e
  | MCAS _ e0 e1 e2 => is_closed X e0 && is_closed X e1 && is_closed X e2
  end.
```

**`finish`** — the finishing function of a spawned thread *(lang/lib/spawn.v:18)*
```coq
Definition finish (m : mty) : val :=
  λ: ["c"; "v"],
    Store Na1Ord m ("c" +ₗ #(Z.of_nat (mty_align m))) "v";; (* Store the result (non-atomically). *)
    Store ScOrd MBool "c" (MLit (VBool true));; (* Signal that we finished (atomically!) *)
    #☠.
```

#### Integers and bytes

**`usize`** — MiniRust's `usize`: unsigned, pointer-sized *(lang/minirust.v:167)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L299)
```coq
Definition usize : IntType := IntTy false PTR_SIZE.
```

**`isize`** — MiniRust's `isize`: signed, pointer-sized (MiniRust has no named `isize`; the linked line builds the same `IntType` for `PtrOffsetFrom`) *(lang/minirust.v:168)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L449)
```coq
Definition isize : IntType := IntTy true PTR_SIZE.
```

**`i8`** — MiniRust's `i8` *(lang/minirust.v:169)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L296)
```coq
Definition i8 : IntType := IntTy true 1.
```

**`u32`** — MiniRust's `u32` (MiniRust has no named `u32`; the linked line builds the same `IntType` as the result type of `CountOnes`) *(lang/minirust.v:175)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L37)
```coq
Definition u32 : IntType := IntTy false 4.
```

**`PTR_SIZE`** — the size of a pointer in bytes *(lang/minirust.v:139)* [(MiniRust link, target.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/prelude/target.md?plain=1#L11)
```coq
Definition PTR_SIZE : nat := PTR_SIZE_aux.(unseal).
```

**`int_in_range`** — the integer is in the range of the integer type *(lang/minirust.v:200)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L303) [(libspecr link, func.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/int/func.rs?plain=1#L139-L142)
```coq
Definition int_in_range (it : IntType) (z : Z) : Prop :=
  if int_signed it then - (int_modulus it / 2) ≤ z < int_modulus it / 2
  else 0 ≤ z < int_modulus it.
```

**`int_bits`** — the number of bits of an integer type *(lang/minirust_ops.v:39)* [(libspecr link, size.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/size.rs?plain=1#L64-L65)
```coq
Definition int_bits (it : IntType) : Z := 8 * Z.of_nat (int_size it).
```

**`bytes_reader`** — the integer that the bytes decode to at an integer type, read at an offset *(lang/minirust.v:1761)*
```coq
Definition bytes_reader bs (offset : nat) (it : IntType) : option Z :=
  decode_int it (list_slice offset (int_size it) bs).
```

**`bytes_le`** — bytes are less defined than others (byte-wise: `Uninit` below anything) *(lang/minirust.v:257)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L705)
```coq
Definition bytes_le : list (AbstractByte) → list (AbstractByte) → Prop :=
  Forall2 byte_le.
```

**`list_slice`** — the slice of `len` elements of a list starting at `offset` *(lang/minirust.v:1646)* [(libspecr link, func.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/list/func.rs?plain=1#L102-L113)
```coq
Definition list_slice {A} (offset len : nat) (l : list A) : list A := take len (drop offset l).
```

**`is_pow2`** — the number is a power of two *(lang/minirust.v:89)* [(libspecr link, func.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/int/func.rs?plain=1#L4-L10)
```coq
Definition is_pow2 (n : nat) : Prop := ∃ k, n = (2 ^ k)%nat.
```

**`abyte`** — MiniRust's abstract bytes *(lang/lang.v:177)* [(MiniRust link, interface.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/interface.md?plain=1#L28)
```coq
Notation abyte := AbstractByte.
```

**`fb_erase`** — the plain byte of a fancy byte (a byte-cell as `Uninit`) *(lang/fvalue.v:265)*
```coq
Definition fb_erase (fb : positive + AbstractByte) : AbstractByte :=
  match fb with inl _ => Uninit | inr b => b end.
```

#### Operators

**`cmp_int`** — the three-way comparison of two integers (`-1`, `0`, `1`) *(lang/minirust_ops.v:223)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L331-L338)
```coq
Definition cmp_int (z1 z2 : Z) : Z := if decide (z1 < z2) then -1 else if decide (z1 = z2) then 0 else 1.
```

**`bool_to_Z`** — a boolean as an integer (`1` or `0`) *(lang/minirust_ops.v:173)*
```coq
Definition bool_to_Z (b : bool) : Z := if b then 1 else 0.
```

**`count_ones`** — MiniRust's `count_ones`: the number of one bits of the two's complement of an integer, at an integer type *(lang/minirust_ops.v:266)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L59)
```coq
Definition count_ones (it : IntType) (z : Z) : Z :=
  foldr (λ i acc, (if Z.testbit z (Z.of_nat i) then 1 else 0) + acc) 0
    (seq 0 (8 * int_size it)).
```

**`int_overflow_op`** — MiniRust's `IntBinOpWithOverflow` operators *(lang/minirust_ops.v:132)* [(MiniRust link, syntax.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/syntax.md?plain=1#L178)
```coq
Inductive int_overflow_op : Set := OAdd | OSub | OMul.
```

**`int_overflow_op_eval`** — the mathematical result of an operator with overflow (before wrapping) *(lang/minirust_ops.v:137)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L301-L305)
```coq
Definition int_overflow_op_eval (op : int_overflow_op) (z1 z2 : Z) : Z :=
  match op with OAdd => z1 + z2 | OSub => z1 - z2 | OMul => z1 * z2 end.
```

**`ord_op`** — the comparison operators of MiniRust's `RelOp` *(lang/minirust_ops.v:156)* [(MiniRust link, syntax.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/syntax.md?plain=1#L191)
```coq
Inductive ord_op : Set := OrdLt | OrdLe | OrdGt | OrdGe | OrdCmp | OrdEq | OrdNe.
```

#### Pointers and layouts

**`block`** — the allocation blocks (provenances) of locations *(lang/minirust.v:69)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L18)
```coq
Definition block : Set := positive.
```

**`addr_ptr`** — the location of an address without provenance *(lang/minirust.v:80)* [(MiniRust link, pointer.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/pointer.md?plain=1#L31)
```coq
Notation addr_ptr a := ((no_provenance, a%Z) : thin_ptr).
```

**`ptr_valid`** — a valid pointer: non-null, its address in the range of `usize` *(lang/minirust.v:225)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L29-L31)
```coq
Definition ptr_valid (l : thin_ptr) : Prop := ptr_valid_range l 0.
```

**`ptr_valid_range`** — the `n` bytes at a location are at valid addresses *(lang/minirust.v:223)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L29-L31)
```coq
Definition ptr_valid_range (l : thin_ptr) (n : nat) : Prop :=
  0 < l.2 ∧ l.2 + Z.of_nat n < int_modulus usize.
```

**`in_ranges`** — an offset is in one of the ranges `(offset, length)` *(lang/minirust.v:3635)*
```coq
Definition in_ranges (rs : list (nat * nat)) (j : nat) : Prop := Exists (λ r, in_range r j) rs.
```

**`meta_kind`** — the kind of pointer metadata: thin, or a length *(lang/minirust.v:396)* [(MiniRust link, pointer.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/pointer.md?plain=1#L147)
```coq
Inductive meta_kind := MKThin | MKLen | MKVtable.
```

**`pm_kind`** — the kind of a pointer metadata *(lang/minirust.v:3964)*
```coq
Definition pm_kind (pm : ptr_meta) : meta_kind :=
  match pm with PMThin => MKThin | PMLen _ => MKLen | PMVtable _ _ => MKVtable end.
```

**`pm_mval`** — the MiniRust value of a pointer metadata *(lang/minirust_ops.v:444)* [(MiniRust link, representation.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/representation.md?plain=1#L193)
```coq
Definition pm_mval (pm : ptr_meta) : Value :=
  match pm with PMThin => VTuple [] | PMLen n => VInt (Z.of_nat n) | PMVtable vtable _ => VPtr vtable end.
```

**`cell_region`** — the byte ranges `(offset, length)` of the cells of a type *(lang/minirust.v:3968)* [(MiniRust link, pointer.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/pointer.md?plain=1#L113)
```coq
Definition cell_region := list (nat * nat).
```

**`array_layout`** — the struct layout of an array of `n` elements of size `sz` and alignment `al` *(lang/minirust.v:3003)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L169-L172)
```coq
Definition array_layout (n sz al : nat) : struct_layout := SL (array_offsets n sz) (n * sz) al.
```

**`sl_mty`** — the MiniRust tuple type of fields laid out by a struct layout *(lang/minirust.v:2772)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L31)
```coq
Definition sl_mty (L : struct_layout) (ms : list mty) : mty :=
  MTuple (zip L.(sl_offsets) ms) L.(sl_size) L.(sl_align).
```

**`lay_strategy`** — MiniRust's `LayoutStrategy`: sized, a slice, a trait object, or a struct with a tail *(lang/minirust.v:412)* [(MiniRust link, pointer.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/pointer.md?plain=1#L92)
```coq
Inductive lay_strategy : Set :=
| LSSized (sz al : nat)
| LSSlice (esz al : nat)
| LSDyn
| LSTail (H : struct_layout) (t : lay_strategy).
```

**`lm_strategy`** — the layout strategy of a layout metadata (MiniRust's `ComputeSize`) *(lang/minirust_ops.v:435)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L150)
```coq
Fixpoint lm_strategy (lm : layout_meta) : lay_strategy :=
  match lm with
  | LMSized sm => LSSized (mty_size sm.(sm_mty)) (mty_align sm.(sm_mty))
  | LMSlice em => LSSlice (mty_size em.(sm_mty)) (mty_align em.(sm_mty))
  | LMTail H _ tm => LSTail H (lm_strategy tm)
  | LMDyn _ => LSDyn
  | LMInvalid _ => LSSized 0 1
  end.
```

**`lm_pointee_ls`** — the layout of the pointee of a safe pointer (MiniRust's `PointeeInfo.layout`): `lm_strategy`, except that an invalid type gets the empty layout of its metadata kind *(lang/minirust_ops.v:457)*
```coq
Fixpoint lm_pointee_ls (lm : layout_meta) : lay_strategy :=
  match lm with
  | LMTail H _ tm => LSTail H (lm_pointee_ls tm)
  | LMInvalid k => kind_ls k
  | _ => lm_strategy lm
  end.
```

**`kind_ls`** — the empty layout strategy of a metadata kind *(lang/minirust_ops.v:454)*
```coq
Definition kind_ls (k : meta_kind) : lay_strategy :=
  match k with MKThin => LSSized 0 1 | MKLen => LSSlice 0 1 | MKVtable => LSDyn end.
```

**`mty_pbytes`** — the payloads of the enums of a MiniRust type, at their offsets *(lang/minirust.v:984)*
```coq
Fixpoint mty_pbytes (m : mty) : pbytes :=
  match m with
  | MInt it => PBInt it (int_lo it) (int_hi it)
  | MBool => PBBool
  | MPtr pt => pt_pbytes pt
  | MTuple fs sz _ =>
      PBTuple ((fix go fs := match fs with
        | [] => [] | (o, f) :: fs => (o, mty_pbytes f) :: go fs end) fs) sz
  | MEnum vars d sz _ =>
      PBEnum d ((fix go vars := match vars with
        | [] => [] | (vm, o, _) :: vars => (o, mty_pbytes vm) :: go vars end) vars) sz
  | MUnion _ _ sz _ => PBAny sz  (* no validity, so no valid read and no niche *)
  end.
```

**`pt_pbytes`** — the possible bytes of a pointer of a pointer type *(lang/minirust.v:975)*
```coq
Definition pt_pbytes (pt : ptr_type) : pbytes :=
  match pt_kind pt with
  | MKThin => PBPtr
  | MKLen => PBTuple [(0%nat, PBPtr); (PTR_SIZE, PBInt usize (int_lo usize) (int_hi usize))] (2 * PTR_SIZE)
  | MKVtable => PBTuple [(0%nat, PBPtr); (PTR_SIZE, PBPtr)] (2 * PTR_SIZE)
  end.
```

**`mty_erase`** — `m` with every pointer type replaced by the raw pointer type of its metadata kind (the MiniRust type of cells and the types of the cell registry) *(lang/minirust.v:1438)*
```coq
Fixpoint mty_erase (m : mty) : mty :=
  match m with
  | MPtr pt => MPtr (PTRaw (pt_kind pt))
  | MTuple fs sz al =>
      MTuple ((fix go fs := match fs with
        | [] => [] | (o, f) :: fs => (o, mty_erase f) :: go fs end) fs) sz al
  | MEnum vars d sz al =>
      MEnum ((fix go vars := match vars with
        | [] => [] | (vm, o, tg) :: vars => (mty_erase vm, o, tg) :: go vars end) vars) d sz al
  | MUnion fs chs sz al =>
      MUnion ((fix go fs := match fs with
        | [] => [] | (o, f) :: fs => (o, mty_erase f) :: go fs end) fs) chs sz al
  | m => m
  end.
```

#### Expressions and states

**`val`** — the values of the language *(lang/lang.v:156)*
```coq
Inductive val :=
| RecV (f : binder) (xl : list binder) (e : expr) `{!Closed (f :b: xl +b+ []) e}
| MLitV (v : Value).
```

**`of_val`** — a value as an expression *(lang/lang.v:162)*
```coq
Definition of_val (v : val) : expr :=
  match v with
  | RecV f x e => Rec f x e
  | MLitV v => MLit v
  end.
```

**`to_val`** — the value of an expression that is a value *(lang/lang.v:168)*
```coq
Definition to_val (e : expr) : option val :=
  match e with
  | Rec f xl e =>
    if decide (Closed (f :b: xl +b+ []) e) then Some (RecV f xl e) else None
  | MLit v => Some (MLitV v)
  | _ => None
  end.
```

**`Closed`** — the expression has no free variables but `X` *(lang/lang.v:150)*
```coq
Class Closed (X : list string) (e : expr) := closed : is_closed X e.
```

**`subst`** — the substitution of a variable by an expression *(lang/lang.v:273)*
```coq
Fixpoint subst (x : string) (es : expr) (e : expr)  : expr :=
  match e with
  | Var y => if bool_decide (y = x) then es else Var y
  | Rec f xl e =>
    Rec f xl $ if bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) then subst x es e else e
  | BinOp op e1 e2 => BinOp op (subst x es e1) (subst x es e2)
  | NdInt => NdInt
  | App e el => App (subst x es e) (map (subst x es) el)
  | Alloc e1 e2 => Alloc (subst x es e1) (subst x es e2)
  | Free e1 e2 e3 => Free (subst x es e1) (subst x es e2) (subst x es e3)
  | Case e el => Case (subst x es e) (map (subst x es) el)
  | Fork e => Fork (subst x es e)
  | GlobalLock => GlobalLock
  | GlobalUnlock => GlobalUnlock
  | MLit v => MLit v
  | Load o m e => Load o m (subst x es e)
  | Store o m e1 e2 => Store o m (subst x es e1) (subst x es e2)
  | MemCopy o m e1 e2 => MemCopy o m (subst x es e1) (subst x es e2)
  | MkTuple el => MkTuple (map (subst x es) el)
  | Proj i e => Proj i (subst x es e)
  | MkVariant t e => MkVariant t (subst x es e)
  | VariantTag e => VariantTag (subst x es e)
  | VariantData e => VariantData (subst x es e)
  | MCAS m e0 e1 e2 => MCAS m (subst x es e0) (subst x es e1) (subst x es e2)
  | GetDiscr m e => GetDiscr m (subst x es e)
  | MkUnion m i e => MkUnion m i (subst x es e)
  | UnOp op e => UnOp op (subst x es e)
  | FnAlloc e => FnAlloc (subst x es e)
  | FnLoad e => FnLoad (subst x es e)
  | VtableAlloc sz al e => VtableAlloc sz al (subst x es e)
  | Abort => Abort
  end.
```

**`subst'`** — the substitution of a binder (none for an anonymous one) *(lang/lang.v:306)*
```coq
Definition subst' (mx : binder) (es : expr) : expr → expr :=
  match mx with BNamed x => subst x es | BAnon => id end.
```

**`Skip`** — a step that does nothing *(lang/lang.v:1424)*
```coq
Notation Skip := (Seq (MLit unitV) (MLit unitV)).
```

**`Seq`** — sequencing *(lang/lang.v:1420)*
```coq
Notation Seq e1 e2 := (Let BAnon e1 e2) (only parsing).
```

**`Newlft`** — the program of a new local lifetime (no operation) *(lang/lang.v:1427)*
```coq
Notation Newlft := (MLit unitV) (only parsing).
```

**`Endlft`** — the program of the end of a local lifetime (three steps) *(lang/lang.v:1428)*
```coq
Notation Endlft := (Seq Skip (Seq Skip Skip)) (only parsing).
```

**`state'`** — the state of the language (its memory part corresponds to MiniRust's `BasicMemory`) *(lang/lang.v:181)* [(MiniRust link, basic.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/mem/basic.md?plain=1#L47)
```coq
Definition state' : Type := gmap thin_ptr (lock_state * abyte).
```

## Types

A VerusBelt `type 𝔄` refines Rust values by a mathematical model of syntactic type `𝔄 : syn_type` (`~~𝔄` is the semantic carrier), with an ownership predicate `ty_gho_own`, a persistent part, a sharing predicate `ty_shr κ`, layout metadata `ty_meta` (MiniRust type `ty_mty`, cells, possible bytes) and a value/bytes view. A resolved value (`resolve_keep`) keeps the resolved ownership `ty_gho_res`, which gives the persistent part and can be shared as the ownership (`ty_share_res`). Types are listed below by their header only; their record bodies are not shown.

### Judgments

**`type`** — the type of semantic types, indexed by a syntactic type *(typing/type.v:709)*
```coq
Record type `{!typeG Σ} 𝔄 := …
```

**`typed_body`** — a function body is well typed in a type context, with a predicate transformer *(typing/programs.v:15)*
```coq
Definition typed_body {𝔄l 𝔅} (E: elctx) (L: llctx) (I: invctx) (C: cctx 𝔅) (T: tctx 𝔄l)
  (e: expr) (tr: predl_trans' 𝔄l 𝔅) : iProp Σ := …
```

**`typed_instr`** — an instruction is well typed: input context, output context, transformer *(typing/programs.v:80)*
```coq
Definition typed_instr {𝔄l 𝔅l} (E: elctx) (L: llctx) (I: invctx)
  (T: tctx 𝔄l) (e: expr) (T': val → tctx 𝔅l) (tr: predl_trans 𝔄l 𝔅l) : Prop := …
```

**`typed_ctx_instr`** — an instruction that may change the lifetime context (`L ⇝ L'`) and the invariant context; `typed_inv_instr` is the notation with `L' = L` *(typing/programs.v:90)*
```coq
Definition typed_ctx_instr {𝔄l 𝔅l} (E: elctx) (L: llctx) (I: invctx)
  (T: tctx 𝔄l) (e: expr) (L': llctx) (I': invctx) (T': val → tctx 𝔅l)
  (tr: predl_trans 𝔄l 𝔅l) : Prop := …
```

**`typed_val`** — a closed value has a (function) type *(typing/programs.v:100)*
```coq
Definition typed_val {ℭ} (v: val) (ty: type (exec_funₛ ℭ)) (a: ~~ (exec_funₛ ℭ)) : Prop := …
```

**`tctx_incl`** — type-context inclusion (with a transformer) *(typing/type_context.v:166)*
```coq
Definition tctx_incl {𝔄l 𝔅l} (E: elctx) (L: llctx) (T: tctx 𝔄l) (T': tctx 𝔅l)
  (tr: predl_trans 𝔄l 𝔅l) : Prop := …
```

**`subtype`** — subtyping, witnessed by a model function `f` *(typing/type.v:2356)*
```coq
Definition subtype `{!typeG Σ} {𝔄 𝔅} E L (ty: type 𝔄) (ty': type 𝔅) (f: 𝔄 →ₛ 𝔅)
  : Prop := …
```

**`eqtype`** — type equivalence, witnessed by an isomorphism *(typing/type.v:2360)*
```coq
Definition eqtype `{!typeG Σ} {𝔄 𝔅} E L (ty: type 𝔄) (ty': type 𝔅)
  (f: 𝔄 →ₛ 𝔅) (g: 𝔅 →ₛ 𝔄) : Prop := …
```

**`resolve`** — resolving a value of `ty` gives the prophecy fact `Φ` *(typing/type.v:2230)*
```coq
Definition resolve `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (ty: type 𝔄) (Φ: ~~ 𝔄 → proph_asn → Prop) : Prop := …
```

**notation `"p ◁ᵥ ty"`** — a value owned at type `ty` *(typing/value_ctx.v:42)*
```coq
Notation "p ◁ᵥ ty" := (TCtx_sem _ p (val_own ty%T)) (at level 55).
```

**notation `"p ◁ᶠ ty"`** — a function value *(typing/type_context.v:110)*
```coq
Notation "p ◁ᶠ ty" := (TCtx_sem _ p (fun_own ty%T)) (at level 55).
```

### Program rules

**`type_let`** — `let x := e1 in e2`: type `e1` as an instruction, then the body *(typing/programs.v:194)*
```coq
Lemma type_let {𝔄l 𝔅l ℭl 𝔇l 𝔈} (T1: tctx 𝔄l) (T2: val → tctx 𝔅l) tr tr' trx
    (T: tctx ℭl) (T': tctx 𝔇l) E L I (C: cctx 𝔈) xb e e' tr_res :
  Closed (xb :b: []) e' →
  typed_instr E L I T1 e T2 tr →
  tctx_extract_ctx E L T1 T T' trx →
  tr_res ≡ trx ∘ (trans_upper tr ∘ tr') →
  (∀v: val, typed_body E L I C (T2 v h++ T') (subst' xb v e') tr') -∗
  typed_body E L I C
    T
    (let: xb := e in e')%E
    tr_res.
```

**`type_seq`** — `e1 ;; e2` *(typing/programs.v:237)*
```coq
Lemma type_seq {𝔄l 𝔅l ℭl 𝔇l 𝔈} (T1: tctx 𝔄l) (T2: tctx 𝔅l)
    (T: tctx ℭl) (T': tctx 𝔇l) E L (I: invctx) (C: cctx 𝔈) e e' tr tr' trx tr_res :
  Closed [] e' →
  typed_instr E L I T1 e (const T2) tr →
  tctx_extract_ctx E L T1 T T' trx →
  tr_res ≡ trx ∘ (trans_upper tr ∘ tr') →
  typed_body E L I C (T2 h++ T') e' tr' -∗
  typed_body E L I C
    T
    (e;; e')%E
    tr_res.
```

**`typed_instr_seq`** — sequencing two instructions; also `typed_instr_let`, `typed_instr_frame`, `typed_instr_incl_l`, `typed_instr_incl_r` *(typing/place_proj_base.v:28)*
```coq
Lemma typed_instr_seq {𝔄l 𝔅l ℭl} E L I (T1: tctx 𝔄l) (T2: tctx 𝔅l) (T3: val → tctx ℭl)
    e1 e2 tr1 tr2 :
  Closed [] e2 →
  typed_instr E L I T1 e1 (const T2) tr1 →
  typed_instr E L I T2 e2 T3 tr2 →
  typed_instr E L I
    T1
    (e1;; e2)
    T3
    (λ post, tr1 (tr2 post)).
```

**`type_newlft`** — start a local lifetime *(typing/programs.v:253)*
```coq
Lemma type_newlft {𝔄l 𝔅} κl E L (I: invctx) (C: cctx 𝔅) (T: tctx 𝔄l) e tr :
  Closed [] e →
  (∀κ, typed_body E (κ ⊑ₗ κl :: L) I C T e tr) -∗
  typed_body E L I C
    T
    (Newlft;; e)
    tr.
```

**`type_endlft`** — end a local lifetime (and resolve/unblock what it blocked) *(typing/programs.v:318)*
```coq
Lemma type_endlft {𝔄l 𝔅l ℭ} (T: tctx 𝔄l) (T' T'': tctx 𝔅l)
    (f: proph_asn → plist indep_interp_of_syn_type 𝔅l → plist indep_interp_of_syn_type 𝔅l → Prop)
    κ κl tru tr e E L I (C: cctx ℭ) :
  Closed [] e →
  resolve_unblock_tctx E (κ ⊑ₗ κl :: L) κ T T' tru →
  unblock_tctx E L κ T' T'' f →
  typed_body E L I C T'' e tr -∗
  typed_body E (κ ⊑ₗ κl :: L) I C
    T
    (Endlft;; e)
    (tru ∘ (λ post xl mask π, ∀ xl', f π xl xl' → tr post xl' mask π)%type).
```

**`type_endlft_gen`** — the same, the unblocked context may change types (claim objects) *(typing/programs.v:278)*
```coq
Lemma type_endlft_gen {𝔄l 𝔅l 𝔇l ℭ} (T: tctx 𝔄l) (T': tctx 𝔅l) (T'': tctx 𝔇l)
    (f: proph_asn → plist indep_interp_of_syn_type 𝔅l → plist indep_interp_of_syn_type 𝔇l → Prop)
    κ κl tru tr e E L I (C: cctx ℭ) :
  Closed [] e →
  resolve_unblock_tctx E (κ ⊑ₗ κl :: L) κ T T' tru →
  unblock_tctx E L κ T' T'' f →
  typed_body E L I C T'' e tr -∗
  typed_body E (κ ⊑ₗ κl :: L) I C
    T
    (Endlft;; e)
    (tru ∘ (λ post xl mask π, ∀ xl', f π xl xl' → tr post xl' mask π)%type).
```

**`typed_body_cctx_mono`** — a body typed with the continuations `C` is typed with more continuations *(typing/programs.v:62)*
```coq
Lemma typed_body_cctx_mono {𝔄l 𝔅} E L (I: invctx) (C C': cctx 𝔅) (T: tctx 𝔄l) e tr :
  C ⊆ C' →
  typed_body E L I C T e tr -∗
  typed_body E L I C'
    T
    e
    tr.
```

**`type_cont_val`** — a continuation value (the closure of a closed body) added to the continuation context *(typing/cont.v:162)*
```coq
Lemma type_cont_val {𝔄l 𝔅l ℭ} bl ec `{!Closed (BAnon :b: bl +b+ []) ec}
    (T': vec val (length bl) → tctx 𝔅l) trk L' I' (T: tctx 𝔄l) e tr E L I (C: cctx ℭ) :
  typed_body E L I (RecV BAnon bl ec ◁cont{L', I', T'} trk :: C) T e tr -∗
  (∀ vl: vec val (length bl), typed_body E L' I' C (T' vl) (subst_v bl vl ec) trk) -∗
  typed_body E L I C
    T
    e
    tr.
```

**`type_cont_norec_multi`** — `letcont: k bl := ec in e`, with `k` typed at several signatures `S` (one entry of the continuation context each); the body `ec` is typed once per signature, and a jump to `k` picks one (joins of paths that reach `k` in different states) *(typing/cont.v:97)*
```coq
Lemma type_cont_norec_multi {𝔄l ℭ} bl (S: list (csig ℭ (length bl)))
    (T: tctx 𝔄l) kb ec e tr E L I (C: cctx ℭ) :
  Closed (kb :b: bl +b+ []) ec →
  Closed (kb :b: []) e →
  (∀k: val, typed_body E L I (csigs_cctx k S ++ C) T (subst' kb k e) tr) -∗
  ([∧ list] s ∈ S, ∀(k: val) (vl: vec val (length bl)),
    typed_body E s.(cs_L) s.(cs_I) C (s.(cs_T) vl) (subst' kb k $ subst_v bl vl ec) s.(cs_tr)) -∗
  typed_body E L I C
    T
    (letcont: kb bl := ec in e)
    tr.
```

**`type_cont_multi`** — the same, recursive (loops): each body is typed with `k` at every signature in the continuation context (Löb induction); the signatures are the states of the loop head *(typing/cont.v:128)*
```coq
Lemma type_cont_multi {𝔄l ℭ} bl (S: list (csig ℭ (length bl)))
    (T: tctx 𝔄l) kb ec e tr E L I (C: cctx ℭ) :
  Closed (kb :b: bl +b+ []) ec →
  Closed (kb :b: []) e →
  (∀k: val, typed_body E L I (csigs_cctx k S ++ C) T (subst' kb k e) tr) -∗
  □ ([∧ list] s ∈ S, ∀(k: val) (vl: vec val (length bl)),
    typed_body E s.(cs_L) s.(cs_I) (csigs_cctx k S ++ C) (s.(cs_T) vl)
      (subst' kb k $ subst_v bl vl ec) s.(cs_tr)) -∗
  typed_body E L I C
    T
    (letcont: kb bl := ec in e)
    tr.
```

**`type_cont_val_multi`** — a continuation value typed at several signatures *(typing/cont.v:146)*
```coq
Lemma type_cont_val_multi {𝔄l ℭ} bl ec `{!Closed (BAnon :b: bl +b+ []) ec}
    (S: list (csig ℭ (length bl))) (T: tctx 𝔄l) e tr E L I (C: cctx ℭ) :
  typed_body E L I (csigs_cctx (RecV BAnon bl ec) S ++ C) T e tr -∗
  ([∧ list] s ∈ S, ∀ vl: vec val (length bl),
    typed_body E s.(cs_L) s.(cs_I) C (s.(cs_T) vl) (subst_v bl vl ec) s.(cs_tr)) -∗
  typed_body E L I C
    T
    e
    tr.
```

**`typed_body_llctx_permut`** — the local lifetime context can be permuted (local lifetimes end in any order) *(typing/programs.v:72)*
```coq
Lemma typed_body_llctx_permut {𝔄l 𝔅} E L L' (I: invctx) (C: cctx 𝔅) (T: tctx 𝔄l) e tr :
  L ≡ₚ L' →
  typed_body E L' I C T e tr -∗
  typed_body E L I C
    T
    e
    tr.
```

**`type_eternalize`** — a local lifetime (no open token) made eternal: removed from `L`, it outlives its parents (`κl ⊑ₑ κ` added to `E`) *(typing/programs.v:265)*
```coq
Lemma type_eternalize {𝔄l 𝔅} κ κl E L (I: invctx) (C: cctx 𝔅) (T: tctx 𝔄l) e tr :
  typed_body (lft_intersect_list κl ⊑ₑ κ :: E) L I C T e tr -∗
  typed_body E (κ ⊑ₗ κl :: L) I C
    T
    e
    tr.
```

**`type_jump_ctx`** — jump to a continuation whose context is the whole context *(typing/cont.v:53)*
```coq
Lemma type_jump_ctx {𝔄l 𝔇 n} (T': vec val n → tctx 𝔄l) k el (vl: vec val n) tr E L
    (I: invctx) (C: cctx 𝔇) :
  IntoVecVal el vl →
  k ◁cont{L, I, T'} tr ∈ C →
  ⊢ typed_body E L I C
      (T' vl)
      (jump: k el)
      tr.
```

**`typed_body_path_closed`** — the paths of the context are closed *(typing/elaborated_drop.v:1301)*
```coq
Lemma typed_body_path_closed {𝔄 𝔄l 𝔅} E L I (C: cctx 𝔅) p (Φ: ~~𝔄 → thread_id → val → iProp Σ)
    (T: tctx 𝔄l) e tr :
  (Closed [] p → ⊢ typed_body E L I C (TCtx_sem 𝔄 p Φ +:: T) e tr) →
  ⊢ typed_body E L I C
      (TCtx_sem 𝔄 p Φ +:: T)
      e
      tr.
```

### Integers, booleans, unit

**`int_ty`** — machine integers of type `it`, refined by `Z` *(typing/int.v:12)*
```coq
Program Definition int_ty (it: IntType) : type (intₛ it) := …
```

**`type_val_int_instr`** — integer literals *(typing/value_ctx.v:581)*
```coq
Lemma type_val_int_instr it (z: Z) E L I :
  int_in_range it z →
  typed_instr E L I
    +[]
    (MLit (VInt z))
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post _, post -[z]).
```

**`type_val_bool_instr`** — Boolean literals *(typing/minirust_ops.v:61)*
```coq
Lemma type_val_bool_instr (b: bool) E L I :
  typed_instr E L I
    +[]
    (MLit (VBool b))
    (λ v, +[v ◁ᵥ bool_ty])
    (λ post _, post -[b]).
```

**`type_lt_instr`** — `p1 < p2` to a boolean; also `type_le_instr`, `type_gt_instr`, `type_ge_instr`, `type_int_eq_instr`, `type_int_ne_instr` (and the `let` forms `type_lt` …) *(typing/minirust_ops.v:1249)*
```coq
Lemma type_lt_instr it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (p1 < p2)
    (λ v, +[v ◁ᵥ bool_ty])
    (λ post '-[z1; z2], post -[bool_decide (z1 < z2)]).
```

**`bool_ty`** — booleans *(typing/bool.v:9)*
```coq
Program Definition bool_ty: type boolₛ := …
```

**`type_if_val`** — branching on a boolean value: both branches in the rest of the context, chosen by `b` *(typing/value_ctx.v:760)*
```coq
Lemma type_if_val {𝔄l 𝔅l ℭ} p (T: tctx 𝔄l) (T': tctx 𝔅l) e1 e2 tr1 tr2 trx E L I
    (C: cctx ℭ) :
  tctx_extract_ctx E L +[p ◁ᵥ bool_ty] T T' trx →
  typed_body E L I C T' e1 tr1 -∗
  typed_body E L I C T' e2 tr2 -∗
  typed_body E L I C
    T
    (if: p then e1 else e2)
    (trx ∘ (λ post '(b -:: vl), if b then tr1 post vl else tr2 post vl)).
```

**`unit_ty`** — `()` *(typing/unit.v:13)*
```coq
Program Definition unit_ty : type unitₛ := …
```

**`type_val_unit_instr`** — the unit value *(typing/value_ctx.v:591)*
```coq
Lemma type_val_unit_instr E L I :
  typed_instr E L I
    +[]
    (MkTuple [])
    (λ v, +[v ◁ᵥ ()])
    (λ post _, post -[()]).
```

### MiniRust operators and intrinsics

`typing/minirust_ops.v`, see `design_docs/minirust-ops.md` for the coverage of MiniRust. UB (overflow of the unchecked operations, a zero divisor, ...) is a precondition of the specification; the wrapping operations give `int_wrap`.

**`type_int_op_instr`** — every integer operation `IntOp op it`: the wrapped result of `int_bin_op_eval`, which must not be UB *(typing/minirust_ops.v:127)*
```coq
Lemma type_int_op_instr op it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (BinOp (IntOp op it) p1 p2)
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[z1; z2], λ mask π, ∃ r, int_bin_op_eval op it z1 z2 = Some r ∧
      post -[int_wrap it r] mask π).
```

**`type_add_instr`** — wrapping `+` (MiniRust's `Add`); also `type_sub_instr`, `type_mul_instr` *(typing/minirust_ops.v:157)*
```coq
Lemma type_add_instr it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (BinOp (IntOp IAdd it) p1 p2)
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[z1; z2], post -[int_wrap it (z1 + z2)]).
```

**`type_add_unchecked_instr`** — unchecked `+`: the result must be in the range of `it`; also `type_sub_unchecked_instr`, `type_mul_unchecked_instr` *(typing/minirust_ops.v:182)*
```coq
Lemma type_add_unchecked_instr it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (BinOp (IntOp IAddUnchecked it) p1 p2)
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[z1; z2], λ mask π, int_in_range it (z1 + z2) ∧ post -[z1 + z2] mask π).
```

**`type_div_instr`** — `/` (truncating): a non-zero divisor and no overflow; also `type_div_exact_instr` *(typing/minirust_ops.v:214)*
```coq
Lemma type_div_instr it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (BinOp (IntOp IDiv it) p1 p2)
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[z1; z2], λ mask π, z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2) ∧ post -[z1 ÷ z2] mask π).
```

**`type_rem_instr`** — `%` (truncating) *(typing/minirust_ops.v:251)*
```coq
Lemma type_rem_instr it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (BinOp (IntOp IRem it) p1 p2)
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[z1; z2], λ mask π, z2 ≠ 0 ∧ int_in_range it (z1 ÷ z2) ∧ post -[Z.rem z1 z2] mask π).
```

**`type_shl_instr`** — wrapping `<<` (the amount modulo the bit width); also `type_shr_instr` *(typing/minirust_ops.v:265)*
```coq
Lemma type_shl_instr it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (BinOp (IntOp IShl it) p1 p2)
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[z1; z2], post -[int_wrap it (Z.shiftl z1 (z2 `mod` int_bits it))]).
```

**`type_shr_unchecked_instr`** — unchecked `>>`: the amount in `[0, int_bits it)`; also `type_shl_unchecked_instr` *(typing/minirust_ops.v:310)*
```coq
Lemma type_shr_unchecked_instr it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (BinOp (IntOp IShrUnchecked it) p1 p2)
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[z1; z2], λ mask π, 0 ≤ z2 < int_bits it ∧ post -[Z.shiftr z1 z2] mask π).
```

**`type_bitand_instr`** — `&`; also `type_bitor_instr`, `type_bitxor_instr` *(typing/minirust_ops.v:322)*
```coq
Lemma type_bitand_instr it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (BinOp (IntOp IBitAnd it) p1 p2)
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[z1; z2], post -[int_wrap it (Z.land z1 z2)]).
```

**`type_int_overflow_instr`** — `IntWithOverflow`: the tuple of the wrapped result and the overflow flag, as a struct at MiniRust's layout *(typing/minirust_ops.v:747)*
```coq
Lemma type_int_overflow_instr op it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (BinOp (IntOvfOp op it) p1 p2)
    (λ v, +[v ◁ᵥ struct_ty (int_overflow_layout it) +[int_ty it; bool_ty]])
    (λ post '-[z1; z2], post -[-[int_wrap it (int_overflow_op_eval op z1 z2);
      bool_decide (¬ int_in_range it (int_overflow_op_eval op z1 z2))]]).
```

**`type_int_overflow_res_instr`** — the result of `IntWithOverflow`; also `type_int_overflow_flag_instr` (the overflow flag) *(typing/minirust_ops.v:374)*
```coq
Lemma type_int_overflow_res_instr op it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (Proj 0 (BinOp (IntOvfOp op it) p1 p2))
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[z1; z2], post -[int_wrap it (int_overflow_op_eval op z1 z2)]).
```

**`type_cmp_instr`** — the three-way comparison of integers (an `i8`) *(typing/minirust_ops.v:419)*
```coq
Lemma type_cmp_instr it p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ int_ty it; p2 ◁ᵥ int_ty it]
    (BinOp CmpOp p1 p2)
    (λ v, +[v ◁ᵥ int_ty i8])
    (λ post '-[z1; z2], post -[cmp_int z1 z2]).
```

**`type_bool_eq_instr`** — the equality of Booleans; also `type_bool_ne_instr`, `type_bool_lt_instr`, `type_bool_le_instr`, `type_bool_gt_instr`, `type_bool_ge_instr` *(typing/minirust_ops.v:431)*
```coq
Lemma type_bool_eq_instr p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ bool_ty; p2 ◁ᵥ bool_ty]
    (p1 = p2)
    (λ v, +[v ◁ᵥ bool_ty])
    (λ post '-[b1; b2], post -[bool_decide (b1 = b2)]).
```

**`type_bool_cmp_instr`** — the three-way comparison of Booleans (an `i8`) *(typing/minirust_ops.v:733)*
```coq
Lemma type_bool_cmp_instr p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ bool_ty; p2 ◁ᵥ bool_ty]
    (BinOp CmpOp p1 p2)
    (λ v, +[v ◁ᵥ int_ty i8])
    (λ post '-[b1; b2], post -[cmp_int (bool_to_Z b1) (bool_to_Z b2)]).
```

**`type_ptr_eq_instr`** — the equality of raw pointers: of their addresses; also `type_ptr_ne_instr` *(typing/minirust_ops.v:488)*
```coq
Lemma type_ptr_eq_instr p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty]
    (p1 = p2)
    (λ v, +[v ◁ᵥ bool_ty])
    (λ post '-[l1; l2], post -[bool_decide (l1.2 = l2.2)]).
```

**`type_ptr_lt_instr`** — the order of raw pointers: of their addresses; also `type_ptr_le_instr`, `type_ptr_gt_instr`, `type_ptr_ge_instr` *(typing/minirust_ops.v:505)*
```coq
Lemma type_ptr_lt_instr p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty]
    (p1 < p2)
    (λ v, +[v ◁ᵥ bool_ty])
    (λ post '-[l1; l2], post -[bool_decide (l1.2 < l2.2)]).
```

**`type_ptr_cmp_instr`** — the three-way comparison of raw pointers: `-1`/`0`/`1`, of their addresses *(typing/minirust_ops.v:550)*
```coq
Lemma type_ptr_cmp_instr p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty]
    (BinOp CmpOp p1 p2)
    (λ v, +[v ◁ᵥ int_ty i8])
    (λ post '-[l1; l2], post -[cmp_int l1.2 l2.2]).
```

**`wptr_cmp`** — the comparison of wide raw pointers: lexicographic on the address and the length *(typing/minirust_ops.v:565)*
```coq
Definition wptr_cmp (x1 x2 : thin_ptr * ptr_meta) : comparison :=
  match Z.compare x1.1.2 x2.1.2 with
  | Eq => Z.compare (Z.of_nat (pm_len x1.2)) (Z.of_nat (pm_len x2.2))
  | c => c
  end.
```

**`type_wptr_rel_instr`** — a Boolean comparison of wide raw pointers (`rptr_ty MKLen`); also `type_wptr_cmp_instr` *(typing/minirust_ops.v:597)*
```coq
Lemma type_wptr_rel_instr op o (f: comparison → bool) p1 p2 E L I :
  bin_op_ord op = Some o →
  (∀ c, ord_result o c = VBool (f c)) →
  typed_instr E L I
    +[p1 ◁ᵥ rptr_ty MKLen; p2 ◁ᵥ rptr_ty MKLen]
    (BinOp op p1 p2)
    (λ v, +[v ◁ᵥ bool_ty])
    (λ post '-[x1; x2], post -[f (wptr_cmp x1 x2)]).
```

**`type_wptr_eq_instr`** — the equality of wide raw pointers: the same address and length; also `type_wptr_ne_instr` *(typing/minirust_ops.v:606)*
```coq
Lemma type_wptr_eq_instr p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ rptr_ty MKLen; p2 ◁ᵥ rptr_ty MKLen]
    (p1 = p2)
    (λ v, +[v ◁ᵥ bool_ty])
    (λ post '-[x1; x2], post -[bool_decide (x1.1.2 = x2.1.2 ∧ pm_len x1.2 = pm_len x2.2)]).
```

**`type_ptr_offset_instr`** — `p +ₗ z` on a raw pointer: the result must be a valid pointer *(typing/minirust_ops.v:643)*
```coq
Lemma type_ptr_offset_instr p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ int_ty isize]
    (p1 +ₗ p2)
    (λ v, +[v ◁ᵥ ptr_ty])
    (λ post '-[l; z], λ mask π, ptr_valid (l +ₗ z) ∧ post -[l +ₗ z] mask π).
```

**`type_ptr_offset_from_instr`** — `PtrOffsetFrom` without `inbounds`: the distance wrapped into `isize` *(typing/minirust_ops.v:654)*
```coq
Lemma type_ptr_offset_from_instr nonneg p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty]
    (BinOp (OffsetFromOp false nonneg) p1 p2)
    (λ v, +[v ◁ᵥ int_ty isize])
    (λ post '-[l1; l2], λ mask π, (nonneg = true → 0 ≤ ptr_distance false l1 l2) ∧
      post -[ptr_distance false l1 l2] mask π).
```

**`thin_ptr_in_range`** — a location in the range of the bytes at `l0` (or just past it) *(typing/minirust_ops.v:770)*
```coq
Definition thin_ptr_in_range (l0: thin_ptr) (n: nat) (l: thin_ptr) : Prop :=
  l.1 = l0.1 ∧ l0.2 ≤ l.2 ≤ l0.2 + n.
```

**`type_offset_inb_own_instr`** — `PtrOffset { inbounds: true }` on a box (kept): an offset in `[0, size]` *(typing/minirust_ops.v:899)*
```coq
Lemma type_offset_inb_own_instr {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ own_ty n ty; p2 ◁ᵥ int_ty isize]
    (BinOp OffsetInbOp p1 p2)
    (λ v, +[p1 ◁ᵥ own_ty n ty; v ◁ᵥ ptr_ty])
    (λ post '-[((l, bs), x); z], λ mask π, 0 ≤ z ≤ ty_bsize ty
      ∧ post -[((l, bs), x); l +ₗ z] mask π).
```

**`type_offset_inb_perm_instr`** — `PtrOffset { inbounds: true }` on a raw pointer with a permission: the pointer and the result in the range of its bytes *(typing/minirust_ops.v:858)*
```coq
Lemma type_offset_inb_perm_instr {𝔄} `{!Sized 𝔄} (ty: type 𝔄) p1 p2 perm E L I :
  typed_instr E L I
    +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ int_ty isize; perm ◁ᵥ points_to_ty ty]
    (BinOp OffsetInbOp p1 p2)
    (λ v, +[v ◁ᵥ ptr_ty; perm ◁ᵥ points_to_ty ty])
    (λ post '-[l; z; ((l0, bs), x)], λ mask π, thin_ptr_in_range l0 (ty_bsize ty) l ∧
      thin_ptr_in_range l0 (ty_bsize ty) (l +ₗ z) ∧ post -[l +ₗ z; ((l0, bs), x)] mask π).
```

**`type_offset_from_inb_perm_instr`** — `PtrOffsetFrom { inbounds: true }` of raw pointers into the bytes of a permission; also `type_offset_from_inb_own_instr` (a box) *(typing/minirust_ops.v:872)*
```coq
Lemma type_offset_from_inb_perm_instr {𝔄} `{!Sized 𝔄} (ty: type 𝔄) nonneg p1 p2 perm E L I :
  typed_instr E L I
    +[p1 ◁ᵥ ptr_ty; p2 ◁ᵥ ptr_ty; perm ◁ᵥ points_to_ty ty]
    (BinOp (OffsetFromOp true nonneg) p1 p2)
    (λ v, +[v ◁ᵥ int_ty isize; perm ◁ᵥ points_to_ty ty])
    (λ post '-[l1; l2; ((l0, bs), x)], λ mask π, thin_ptr_in_range l0 (ty_bsize ty) l1 ∧
      thin_ptr_in_range l0 (ty_bsize ty) l2 ∧ int_in_range isize (l1.2 - l2.2) ∧
      (nonneg = true → l2.2 ≤ l1.2) ∧ post -[l1.2 - l2.2; ((l0, bs), x)] mask π).
```

**`type_expose_instr`** — `PointerExposeProvenance`: the address *(typing/minirust_ops.v:667)*
```coq
Lemma type_expose_instr p E L I :
  typed_instr E L I
    +[p ◁ᵥ ptr_ty]
    (UnOp ExposeOp p)
    (λ v, +[v ◁ᵥ int_ty usize])
    (λ post '-[l], post -[l.2]).
```

**`type_thin_ptr_instr`** — `GetThinPointer` *(typing/minirust_ops.v:679)*
```coq
Lemma type_thin_ptr_instr k p E L I :
  typed_instr E L I
    +[p ◁ᵥ rptr_ty k]
    (UnOp ThinPtrOp p)
    (λ v, +[v ◁ᵥ ptr_ty])
    (λ post '-[x], post -[x.1]).
```

**`type_meta_rptr_instr`** — `GetMetadata` of a fat raw pointer: its length; also `type_meta_thin_instr` (`()`) *(typing/minirust_ops.v:934)*
```coq
Lemma type_meta_rptr_instr p E L I :
  typed_instr E L I
    +[p ◁ᵥ rptr_ty MKLen]
    (UnOp MetaOp p)
    (λ v, +[v ◁ᵥ int_ty usize])
    (λ post '-[x], post -[Z.of_nat (pm_len x.2)]).
```

**`type_size_of_instr`** — `ComputeSize` from any metadata: `ls_size_align` must succeed; also `type_align_of_instr` *(typing/minirust_ops.v:970)*
```coq
Lemma type_size_of_instr {𝔄} `{!NoCell 𝔄} ls (ty: type 𝔄) p E L I :
  typed_instr E L I
    +[p ◁ᵥ ty]
    (UnOp (SizeOfOp ls) p)
    (λ v, +[v ◁ᵥ int_ty usize])
    (λ post '-[x], λ mask π, ∀ w, ty.(ty_val) x = Some w → ∃ sz al,
      ls_size_align no_vtables ls w = Some (sz, al) ∧ int_in_range usize sz
        ∧ post -[Z.of_nat sz] mask π).
```

**`type_size_of_slice_instr`** — `ComputeSize` of a slice; also `type_align_of_slice_instr` *(typing/minirust_ops.v:690)*
```coq
Lemma type_size_of_slice_instr esz al p E L I :
  typed_instr E L I
    +[p ◁ᵥ int_ty usize]
    (UnOp (SizeOfOp (LSSlice esz al)) p)
    (λ v, +[v ◁ᵥ int_ty usize])
    (λ post '-[n], λ mask π, int_in_range usize (n * esz) ∧ post -[n * esz] mask π).
```

**`type_size_of_sized_instr`** — `ComputeSize` of a sized type; also `type_align_of_sized_instr` *(typing/minirust_ops.v:983)*
```coq
Lemma type_size_of_sized_instr (sz al: nat) p E L I :
  int_in_range usize sz →
  typed_instr E L I
    +[p ◁ᵥ ()]
    (UnOp (SizeOfOp (LSSized sz al)) p)
    (λ v, +[v ◁ᵥ int_ty usize])
    (λ post '-[_], post -[Z.of_nat sz]).
```

**`type_size_of_tail_instr`** — `ComputeSize` of a struct with a tail whose metadata is a length; also `type_align_of_tail_instr` *(typing/minirust_ops.v:1015)*
```coq
Lemma type_size_of_tail_instr H t p E L I :
  typed_instr E L I
    +[p ◁ᵥ int_ty usize]
    (UnOp (SizeOfOp (LSTail H t)) p)
    (λ v, +[v ◁ᵥ int_ty usize])
    (λ post '-[n], λ mask π, ∃ sz al, ls_size_align no_vtables (LSTail H t) (VInt n) = Some (sz, al)
      ∧
      int_in_range usize sz ∧ post -[Z.of_nat sz] mask π).
```

**`type_neg_instr`** — wrapping `-`; also `type_bitnot_instr` *(typing/minirust_ops.v:1163)*
```coq
Lemma type_neg_instr it p E L I :
  typed_instr E L I
    +[p ◁ᵥ int_ty it]
    (UnOp (IntUnOp INeg it) p)
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[z], post -[int_wrap it (- z)]).
```

**`type_count_ones_instr`** — `ctpop`: a `u32` *(typing/minirust_ops.v:1192)*
```coq
Lemma type_count_ones_instr it p E L I :
  (int_size it ≤ 16)%nat →
  typed_instr E L I
    +[p ◁ᵥ int_ty it]
    (UnOp (IntUnOp ICountOnes it) p)
    (λ v, +[v ◁ᵥ int_ty u32])
    (λ post '-[z], post -[count_ones it z]).
```

**`type_int_cast_instr`** — `IntToInt` casts: the wrapping into the new type *(typing/minirust_ops.v:1203)*
```coq
Lemma type_int_cast_instr it it' p E L I :
  (0 < int_size it')%nat →
  typed_instr E L I
    +[p ◁ᵥ int_ty it]
    (UnOp (IntCastOp it') p)
    (λ v, +[v ◁ᵥ int_ty it'])
    (λ post '-[z], post -[int_wrap it' z]).
```

**`type_transmute_instr`** — generic transmute: the bytes of the value must represent the result *(typing/minirust_ops.v:1041)*
```coq
Lemma type_transmute_instr {𝔄 𝔅} `{!NoCell 𝔄, !NoCell 𝔅} (ty1: type 𝔄) (ty2: type 𝔅)
    `{!GhostTrivial ty2} (f: ~~𝔄 → ~~𝔅) (P: ~~𝔄 → Prop) p E L I :
  ty_bsize ty1 = ty_bsize ty2 →
  (∀ x w, ty1.(ty_val) x = Some w → P x → ty_bytes ty2 (f x) (encode_value (ty_mty ty1) w)) →
  (∀ σ y w, ty2.(ty_val) y = Some w → check_value σ (ty_mty ty2) w) →
  typed_instr E L I
    +[p ◁ᵥ ty1]
    (UnOp (TransmuteOp (ty_mty ty1) (ty_mty ty2)) p)
    (λ v, +[v ◁ᵥ ty2])
    (λ post '-[x], λ mask π, P x ∧ post -[f x] mask π).
```

**`type_transmute_int_instr`** — transmutes between integer types of the same size; also `type_transmute_bool_int_instr`, `type_transmute_int_bool_instr` (precondition `0` or `1`) *(typing/minirust_ops.v:1215)*
```coq
Lemma type_transmute_int_instr it it' p E L I :
  int_size it = int_size it' →
  (0 < int_size it')%nat →
  typed_instr E L I
    +[p ◁ᵥ int_ty it]
    (UnOp (TransmuteOp (MInt it) (MInt it')) p)
    (λ v, +[v ◁ᵥ int_ty it'])
    (λ post '-[z], post -[int_wrap it' z]).
```

**`type_transmute_ptr_int_instr`** — a pointer to an integer of pointer size: its address, wrapped *(typing/minirust_ops.v:1148)*
```coq
Lemma type_transmute_ptr_int_instr it p E L I :
  int_size it = PTR_SIZE →
  typed_instr E L I
    +[p ◁ᵥ ptr_ty]
    (UnOp (TransmuteOp (ptr_mty MKThin) (MInt it)) p)
    (λ v, +[v ◁ᵥ int_ty it])
    (λ post '-[l], post -[int_wrap it l.2]).
```

**`type_transmute_int_ptr_instr`** — an integer of pointer size to a pointer without provenance at its wrapped address (non-null) *(typing/minirust_ops.v:1118)*
```coq
Lemma type_transmute_int_ptr_instr it p E L I :
  int_size it = PTR_SIZE →
  typed_instr E L I
    +[p ◁ᵥ int_ty it]
    (UnOp (TransmuteOp (MInt it) (ptr_mty MKThin)) p)
    (λ v, +[v ◁ᵥ ptr_ty])
    (λ post '-[z], λ mask π, int_wrap usize z ≠ 0 ∧ post -[addr_ptr (int_wrap usize z)] mask π).
```

**`type_ptr_without_provenance_instr`** — MiniRust's `PointerWithoutProvenance(addr)`: the literal `addr_ptr a` *(typing/minirust_ops.v:1136)*
```coq
Lemma type_ptr_without_provenance_instr a E L I :
  ptr_valid (addr_ptr a) →
  typed_instr E L I
    +[]
    (MLit (VPtr (addr_ptr a)))
    (λ v, +[v ◁ᵥ ptr_ty])
    (λ post _, post -[addr_ptr a]).
```

**`type_assume_instr`** — `Assume`: the condition must hold *(typing/minirust_ops.v:1232)*
```coq
Lemma type_assume_instr p E L I :
  typed_instr E L I
    +[p ◁ᵥ bool_ty]
    (assume p)
    (λ _, +[])
    (λ post '-[b], λ mask π, b = true ∧ post -[] mask π).
```

**`type_abort`** — `Abort`: any specification *(typing/minirust_ops.v:1244)*
```coq
Lemma type_abort {𝔄l 𝔅} (C: cctx 𝔅) (T: tctx 𝔄l) E L I :
  ⊢ typed_body E L I C
      T
      Abort
      (λ _ _ _ _, True%type).
```

### Uninitialized memory

**`uninit`** — `uninit lm`: uninitialized memory of the layout metadata `lm` (a `wf_ulm`: of the form `uninit_meta _`); its value is nothing, or the length for the layout of a slice *(typing/uninit.v:15)*
```coq
Program Definition uninit (lm: wf_ulm) : type (uninit_lmₛ lm) := …
```

**`uninit_meta`** — the metadata of uninitialized memory of a layout: the same sizes, alignments and kind; no cells, any bytes, padding-only MiniRust types *(lang/minirust.v:4321)*
```coq
Fixpoint uninit_meta (lm : layout_meta) : layout_meta :=
  match lm with
  | LMSized sm => LMSized (pad_sm sm.(sm_mty))
  | LMSlice em => LMSlice (pad_sm em.(sm_mty))
  | LMTail H hms tm => LMTail H (pad_mty <$> hms) (uninit_meta tm)
  | LMInvalid k => LMInvalid k
  | LMDyn _ => LMDyn true
  end.
```

**`ulm_car`** — the values of `uninit_lmₛ lm`: nothing when sized, the length when the pointers to it are fat *(prophecy/syn_type.v:67)*
```coq
Definition ulm_car (k: meta_kind) : Type :=
  match k with MKThin => unit | MKLen => nat | MKVtable => thin_ptr * mty end.
```

**`ulm_fval`** — the fancy value of uninitialized memory: the value its bytes decode to, tagged with the metadata of a trait object (`fv_tag`) *(prophecy/syn_type.v:75)*
```coq
Definition ulm_fval (lm: layout_meta) (pm: ptr_meta) : FValue := fv_tag pm (fv_lift (ulm_val lm pm)).
```

**`uninit_sz`** — `↯{a} n` is `uninit_sz n a`: `n` uninitialized bytes, alignment `a` (`ulm_sz n a`) *(typing/uninit.v:59)*
```coq
Notation uninit_sz n a := (uninit (ulm_sz n a)).
```

**`syn_ulm`** — the metadata of uninitialized memory of the layout of `𝔅` (`ulm_sz` of its size and alignment for a sized `𝔅`, `syn_ulm_sized`) *(typing/uninit_lm.v:15)*
```coq
Definition syn_ulm (𝔅: syn_type) : wf_ulm :=
  mk_wf_ulm (uninit_meta (syn_meta 𝔅)) (ulm_wfb_uninit_meta _ (syn_meta_wf 𝔅)).
```

**`uninit_of`** — the value of uninitialized memory at the metadata of a value (nothing, or its length) *(typing/uninit_lm.v:32)*
```coq
Definition uninit_of {𝔅} (y: ~~𝔅) : ~~ (uninit_lmₛ (syn_ulm 𝔅)) :=
  match lm_kind (uninit_meta (syn_meta 𝔅)) as k return ulm_car k with
  | MKLen => match syn_pmeta y with PMLen n => n | _ => 0%nat end
  | MKVtable => match syn_pmeta y with PMVtable vtable m => (vtable, m) | _ => inhabitant end
  | MKThin => ()
  end.
```

**`uninit_plus_struct`** — splitting uninitialized memory into a pair *(typing/uninit.v:171)*
```coq
Lemma uninit_plus_struct E L m n a :
  is_pow2 a →
  Nat.divide a m →
  Nat.divide a n →
  eqtype E L (↯{a} (m + n)) (struct_ty (uninit_pair_layout m n a) +[↯{a} m; ↯{a} n]%T)
    uninit_split_structₛ uninit_join_structₛ.
```

### Boxes (owned pointers)

**`own_ty`** — `own_ty n ty`: an owned pointer to `ty` in a block of `own_blk n ty x` bytes; its value `((l, fbs), x)` has the exact fancy bytes `fbs` of the pointee *(typing/own.v:1179)*
```coq
Program Definition own_ty {𝔄} (n: nat) (ty: type 𝔄) : type (boxₛ 𝔄) := …
```

**`own_ty_fbytes_ok`** — the bytes of a box are fancy bytes of its pointee (`syn_vfbytes_ok`) *(typing/own.v:1333)*
```coq
Lemma own_ty_fbytes_ok {𝔄} n (ty: type 𝔄) x d g tid :
  (own_ty n ty).(ty_gho_own) x d g tid -∗
  ⌜syn_vfbytes_ok (bx_val x) (bx_fbs x)⌝.
```

**`own_blk`** — the block size of a box: `n` for a sized pointee, the size of the value for a slice *(typing/own.v:1125)*
```coq
Definition own_blk {𝔄} (n: nat) (ty: type 𝔄) (x: ~~𝔄) : nat :=
  if syn_sized 𝔄 then n else ty_vsize ty x.
```

**`type_new_bytes_instr`** — allocation produces a box of uninitialized bytes *(typing/subtype.v:46)*
```coq
Lemma type_new_bytes_instr (n a: nat) E L I :
  (0 < n)%nat →
  int_in_range isize n →
  is_pow2 a →
  Nat.divide a n →
  typed_instr E L I
    +[]
    (Alloc #n #a)
    (λ v, +[v ◁ᵥ own_ty n (↯{a} n)])
    (λ post _ mask π, ∀ l junk, post -[((l, replicate n (inr Uninit)), junk)] mask π).
```

**`type_storage_live_instr`** — `StorageLive` of an allocation-backed local: a box of uninitialized bytes *(typing/storage.v:15)*
```coq
Lemma type_storage_live_instr (n a: nat) E L I :
  (0 < n)%nat →
  int_in_range isize n →
  is_pow2 a →
  Nat.divide a n →
  typed_instr E L I
    +[]
    (storage_live n a)
    (λ v, +[v ◁ᵥ own_ty n (↯{a} n)%T])
    (λ post _ mask π, ∀ l junk, post -[((l, replicate n (inr Uninit)), junk)] mask π).
```

**`type_storage_dead_instr`** — `StorageDead` of an allocation-backed local (an owned place): its boxes dropped, its value resolved, its storage freed *(typing/storage.v:24)*
```coq
Lemma type_storage_dead_instr {𝔄} E L I p n a (lt: lty 𝔄) Φ :
  lty_freeb lt = true →
  n = lty_size lt →
  a = lty_align lt →
  lty_resolve E L lt Φ →
  typed_instr E L I
    +[p ◁ₗown{n} lt]
    (drop_boxes lt p #☠;; storage_dead n a p)
    (λ _, +[])
    (λ post '-[x], λ mask π, Φ x.1.2 π → post -[] mask π).
```

**`type_load_own_ty_copy_instr`** — copy out of a box value *(typing/value_ctx.v:657)*
```coq
Lemma type_load_own_ty_copy_instr {𝔄} n (ty: type 𝔄) p E L I :
  Copy ty →
  lctx_lft_alive E L (ty_lft ty) →
  typed_instr E L I
    +[p ◁ᵥ own_ty n ty]
    (Load Na1Ord (ty_mty ty) p)
    (λ v, +[p ◁ᵥ own_ty n ty; v ◁ᵥ ty])
    (λ post '-[a], post -[a; a.2]).
```

**`type_store_own_ty_instr`** — a typed store into a box value: the box has the bytes written by the store (`syn_sbytes`), the canonical bytes of the new value (`syn_venc`) for a type without cells *(typing/value_ctx.v:693)*
```coq
Lemma type_store_own_ty_instr {𝔄} n (ty: type 𝔄) p q E L I :
  typed_instr E L I
    +[p ◁ᵥ own_ty n ty; q ◁ᵥ ty]
    (Store Na1Ord (ty_mty ty) p q)
    (λ _, +[p ◁ᵥ own_ty n ty])
    (λ post '-[a; y], λ mask π, ∀ fb, (syn_nocell 𝔄 → syn_venc y = Some fb) →
      syn_sbytes y fb → post -[((a.1.1, fb), y)] mask π).
```

**`own_ty_subtype`** — boxes are covariant *(typing/subtype.v:143)*
```coq
Lemma own_ty_subtype {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} E L n (f: 𝔄 →ₛ 𝔅) ty ty' :
  subtype E L ty ty' f →
  subtype E L (own_ty n ty) (own_ty n ty') (box_mapₛ f).
```

**`own_ty_resolve`** — resolving a box resolves its contents *(typing/own.v:1450)*
```coq
Lemma own_ty_resolve {𝔄} E L n (ty: type 𝔄) Φ :
  resolve E L ty Φ →
  resolve E L (own_ty n ty) (λ '(_, v), Φ v).
```

### Shared references

**`shr_ty`** — `&shr{κ} ty` *(typing/shr_bor.v:80)*
```coq
Program Definition shr_ty {𝔄} (κ: lft) (ty: type 𝔄) : type (at_thin_ptrₛ 𝔄) := …
```

**`type_load_shr_ty_copy_instr`** — copy out of a shared reference *(typing/shr_bor.v:228)*
```coq
Lemma type_load_shr_ty_copy_instr {𝔄} κ (ty: type 𝔄) p E L I :
  Copy ty →
  lctx_lft_alive E L κ →
  lctx_lft_alive E L (ty_lft ty) →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} ty]
    (Load Na1Ord (ty_mty ty) p)
    (λ v, +[p ◁ᵥ &shr{κ} ty; v ◁ᵥ ty])
    (λ post '-[a], post -[a; a.2]).
```

**`shr_ty_subtype`** — `&shr` is covariant in the type and contravariant in the lifetime *(typing/subtype.v:171)*
```coq
Lemma shr_ty_subtype {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} E L κ κ' (f: 𝔄 →ₛ 𝔅) ty ty' :
  lctx_lft_incl E L κ' κ →
  subtype E L ty ty' f →
  subtype E L (&shr{κ} ty) (&shr{κ'} ty') (at_thin_ptr_mapₛ f).
```

### Unique (mutable) borrows

**`uniq_ty`** — `&uniq{κ} ty`: refined by (current value, prophesied final value) *(typing/uniq_bor.v:107)*
```coq
Program Definition uniq_ty {𝔄} (κ: lft) (ty: type 𝔄) : type (uniq_borₛ 𝔄) := …
```

**`uniq_resolve`** — resolving `&uniq` fixes the prophecy to the current value *(typing/uniq_bor.v:368)*
```coq
Lemma uniq_resolve {𝔄} E L κ (ty: type 𝔄) :
  lctx_lft_alive E L κ →
  resolve E L (&uniq{κ} ty) (λ x π, snd (vπ x π) = fst (vπ x π)).
```

**`uniq_ty_subtype`** — `&uniq` is invariant in the type *(typing/subtype.v:182)*
```coq
Lemma uniq_ty_subtype {𝔄} E L κ κ' (ty ty': type 𝔄) :
  lctx_lft_incl E L κ' κ →
  eqtype E L ty ty' idₛ idₛ →
  subtype E L (&uniq{κ} ty) (&uniq{κ'} ty') idₛ.
```

### Structs

**`gstruct_ty`** — `gstruct_ty L u tyl`: a struct of the types `tyl` with layout `L`; `struct_ty L tyl` (notation) is `u = false`, `tstruct_ty L tyl` is `u = true` (the last field is the tail, which may be unsized, §13) *(typing/struct.v:357)*
```coq
Definition gstruct_ty {𝔄l} (L: struct_layout) (u: bool) (tyl: typel 𝔄l) : type (gstructₛ L u 𝔄l) :=
  gstruct_of L u tyl.
```

**`cstruct_ty`** — `struct_ty` at the C layout (`repr(C)`) of its field types *(typing/struct.v:382)*
```coq
Notation cstruct_ty tyl := (struct_ty (c_layout (syn_mty <$> typel_idx tyl)) tyl).
```

**`type_mk_struct_val_instr`** — build a struct value from its fields *(typing/value_ctx.v:643)*
```coq
Lemma type_mk_struct_val_instr {𝔄l} L (tyl: typel 𝔄l) (pl: plistc path 𝔄l) el E L' I :
  IntoPlistc el pl →
  typed_instr E L' I
    (hzip_with (λ _ ty q, q ◁ᵥ ty) tyl pl)
    (MkTuple el)
    (λ v, +[v ◁ᵥ struct_ty L tyl])
    (λ post al, post -[al]).
```

**`struct_subtype`** — componentwise subtyping *(typing/struct.v:641)*
```coq
Lemma struct_subtype {𝔄l 𝔅l} `{!TCForall Sized 𝔄l, !TCForall Sized 𝔅l} E L' L
    (tyl: typel 𝔄l) (tyl': typel 𝔅l) fl :
  subtypel E L' tyl tyl' fl →
  subtype E L' (struct_ty L tyl) (struct_ty L tyl') (struct_mapₛ L fl).
```

**`struct_resolve`** — componentwise resolution *(typing/struct.v:589)*
```coq
Lemma struct_resolve {𝔄l} L {u} (tyl: typel 𝔄l) Φl E L' :
  resolvel E L' tyl Φl →
  resolve E L' (gstruct_ty L u tyl) (λ al π, pforall (λ _ '(Φ, a), Φ a π) (pzip Φl al)).
```

### Enums

**`enum_ty`** — an enum of the types `tyl` with enum layout `EL` *(typing/sum.v:61)*
```coq
Program Definition enum_ty {𝔄l} (EL: enum_layout) (tyl: typel 𝔄l)
    : type (enumₛ EL 𝔄l) := …
```

**`type_mk_variant_val_instr`** — build a variant value *(typing/value_ctx.v:612)*
```coq
Lemma type_mk_variant_val_instr {EL 𝔄l} (tyl: typel 𝔄l) (i: fin (length 𝔄l)) (t: Z) p E L I :
  t = Z.of_nat (fin_to_nat i) →
  typed_instr E L I
    +[p ◁ᵥ tyl +!! i]
    (MkVariant t p)
    (λ v, +[v ◁ᵥ enum_ty EL tyl])
    (λ post '-[a], post -[pinj i a]).
```

**`enum_subtype`** — variantwise subtyping *(typing/sum.v:412)*
```coq
Lemma enum_subtype {EL 𝔄l 𝔅l} E L (tyl: typel 𝔄l) (tyl': typel 𝔅l) fl :
  subtypel E L tyl tyl' fl →
  subtype E L (enum_ty EL tyl) (enum_ty EL tyl') ((enum_mapₛ EL fl)).
```

**`enum_resolve`** — variantwise resolution *(typing/sum.v:330)*
```coq
Lemma enum_resolve {EL 𝔄l} E L (tyl: typel 𝔄l) Φl :
  resolvel E L tyl Φl →
  resolve E L (enum_ty EL tyl) (λ s, let 'xinj i x := to_xsum s in (Φl -!! i) x).
```

### Unions

`unionₛ UL 𝔄l`: the spec value is the chunks (fancy bytes) and an optional value per field (`Some` = valid field); the prophetic value has no chunks. `syn_val` checks that each `Some` entry is what the chunks decode to at its field (`union_val`).

**`union_meta`** — the layout metadata of a union: the cells of its fields at their offsets (Rust's conservative `!Freeze` for unions), any bytes *(prophecy/syn_type.v:966)*
```coq
Definition union_meta (UL : union_layout) (ms : list mty) (cs : list cell_region) : layout_meta :=
  LMSized (SM (union_mty UL ms)
    (concat (zip_with cells_shift (union_lay UL ms).(ul_offsets) cs))
    (PBAny (mty_size (union_mty UL ms)))).
```

**`union_val`** — the MiniRust value of a union: `VUnion` of its chunks, if the `Some` entries are valid *(prophecy/syn_type.v:1064)*
```coq
Definition union_val (UL : union_layout) (ms : list mty) (cs : list (list AbstractByte))
    (ovs : list (option (option Value))) : option Value :=
  let L := union_lay UL ms in
  let bs := encode_value (union_mty UL ms) (VUnion cs) in
  if bool_decide (Forall2 (λ c ch, length c = ch.2) cs L.(ul_chunks)) &&
     forallb (λ e, ufield_okb bs e.1.1 e.1.2 e.2) (zip (zip L.(ul_offsets) ms) ovs)
  then Some (VUnion cs) else None.
```

**`ufield_okb`** — the validity check of one entry *(prophecy/syn_type.v:1058)*
```coq
Definition ufield_okb (bs : list AbstractByte) (o : nat) (m : mty) (oov : option (option Value)) : bool :=
  match oov with
  | Some (Some v) => bool_decide (decode_value m (list_slice o (mty_size m) bs) = Some v)
  | Some None => false
  | None => true
  end.
```

**`uothers_nocell`** — the valid entries other than `i` have types without cells (precondition of the field write) *(prophecy/syn_type.v:3340)*
```coq
Definition uothers_nocell {UL 𝔄l} (i: fin (length 𝔄l)) (x: ~~(unionₛ UL 𝔄l)) : Prop :=
  ∀ j : fin (length 𝔄l), j ≠ i → is_Some (x.2 -!! j) → syn_nocell (𝔄l !!ₗ j).
```

**`uall_nocell`** — no valid entry has a type with cells (precondition of R1) *(prophecy/syn_type.v:3343)*
```coq
Definition uall_nocell {UL 𝔄l} (x: ~~(unionₛ UL 𝔄l)) : Prop :=
  ∀ j : fin (length 𝔄l), is_Some (x.2 -!! j) → syn_nocell (𝔄l !!ₗ j).
```

**`union_nocell`** — a union has no cells if its fields have none *(typing/union.v:304)*
```coq
Global Instance union_nocell UL 𝔄l :
  NoCellL 𝔄l →
  NoCell (unionₛ UL 𝔄l).
```

**`union_ty`** — a union of the types `tyl` with union layout `UL`; it owns its `Some` entries *(typing/union.v:185)*
```coq
Fixpoint union_ty {𝔄l} (UL: union_layout) (tyl: typel 𝔄l) : type (unionₛ UL 𝔄l) :=
  match tyl in hlist _ 𝔄l return type (unionₛ UL 𝔄l) with
  | +[] => unil_ty UL
  | ty +:: tyl' => ucons_ty UL ty (union_ty UL tyl')
  end.
```

**`ucons_ty`** — a union with one more (first) field *(typing/union.v:75)*
```coq
Program Definition ucons_ty {𝔄 𝔄l} (UL: union_layout) (ty: type 𝔄) (ty': type (unionₛ UL 𝔄l))
    : type (unionₛ UL (𝔄 :: 𝔄l)) := …
```

**`union_copy`** — a union is `Copy` when its fields are *(typing/union.v:221)*
```coq
Global Instance union_copy {𝔄l} UL (tyl: typel 𝔄l) :
  ListCopy tyl →
  Copy (union_ty UL tyl).
```

**`union_send`** — a union is `Send` when its fields are *(typing/union.v:234)*
```coq
Global Instance union_send {𝔄l} UL (tyl: typel 𝔄l) :
  ListSend tyl →
  Send (union_ty UL tyl).
```

**`union_sync`** — a union is `Sync` when its fields are *(typing/union.v:251)*
```coq
Global Instance union_sync {𝔄l} UL (tyl: typel 𝔄l) :
  ListSync tyl →
  Sync (union_ty UL tyl).
```

**`union_resolve`** — resolving a union resolves its `Some` entries *(typing/union.v:362)*
```coq
Lemma union_resolve {𝔄l} UL (tyl: typel 𝔄l) Φl E L' :
  resolvel E L' tyl Φl →
  resolve E L' (union_ty UL tyl) (λ x π, ∀ i y, x.2 -!! i = Some y → (Φl -!! i) y π).
```

**`ucanon`** — the chunks of the union value of one field (MiniRust's `ValueExpr::Union`) *(prophecy/syn_type.v:2741)*
```coq
Definition ucanon (UL: union_layout) (𝔄l: syn_typel) (i: fin (length 𝔄l)) (a: ~~(𝔄l !!ₗ i))
    : list (list fbyte) :=
  match syn_val a with
  | Some v => map (map inr) (union_chunks (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks)
      (list_inserts (union_offset UL 𝔄l i) (encode_value (syn_mty (𝔄l !!ₗ i)) v)
        (replicate (union_lay UL (syn_mty <$> 𝔄l)).(ul_size) Uninit)))
  | None => []
  end.
```

**`syn_val_ucanon`** — the union value of one field is valid *(prophecy/syn_type.v:3159)*
```coq
Lemma syn_val_ucanon UL 𝔄l (i: fin (length 𝔄l)) (a: ~~(𝔄l !!ₗ i)) v :
  syn_val a = Some v →
  syn_val (𝔄:=unionₛ UL 𝔄l) (ucanon UL 𝔄l i a, ponly i (Some a)) =
    Some (VUnion (union_chunks (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks)
      (list_inserts (union_offset UL 𝔄l i) (encode_value (syn_mty (𝔄l !!ₗ i)) v)
        (replicate (union_lay UL (syn_mty <$> 𝔄l)).(ul_size) Uninit)))).
```

**`type_mk_union_instr`** — build a union value of one field (`MkUnion`); its chunks are `ucanon` for a field type without cells, `ucanon_f` otherwise *(typing/union_val.v:81)*
```coq
Lemma type_mk_union_instr {𝔄l} UL (tyl: typel 𝔄l) (i: fin (length 𝔄l)) p E L I :
  typed_instr E L I
    +[p ◁ᵥ tyl +!! i]
    (MkUnion (syn_mty (unionₛ UL 𝔄l)) i p)
    (λ v, +[v ◁ᵥ union_ty UL tyl])
    (λ post '-[a], post -[(if syn_nocell (𝔄l !!ₗ i) then ucanon UL 𝔄l i a else ucanon_f UL 𝔄l i a,
      ponly i (Some a))]).
```

**`ucanon_f`** — the chunks of the union value of one field, for any value: the canonical fancy bytes of the field (with the canonical labels of its cells) over `Uninit` *(prophecy/syn_type.v:3706)*
```coq
Definition ucanon_f (UL: union_layout) (𝔄l: syn_typel) (i: fin (length 𝔄l)) (a: ~~(𝔄l !!ₗ i))
    : list (list fbyte) :=
  union_fchunks UL 𝔄l
    (list_inserts (union_offset UL 𝔄l i) (syn_cfbytes a) (replicate (union_size UL 𝔄l) (inr Uninit))).
```

**`union_mapₛ`** — the field-wise map of a union: the chunks are kept, each `Some` entry is mapped by its field's map *(prophecy/syn_type.v:2474)*
```coq
Program Definition union_mapₛ {𝔄l 𝔅l} (UL: union_layout) (fl : plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l)
    : unionₛ UL 𝔄l →ₛ unionₛ UL 𝔅l := …
```

**`union_subtype`** — field-wise (covariant) subtyping: same field MiniRust types (fields may have cells) *(typing/union.v:733)*
```coq
Lemma union_subtype {𝔄l 𝔅l} E L UL (tyl: typel 𝔄l)
    (tyl': typel 𝔅l) fl :
  syn_mty <$> 𝔄l = syn_mty <$> 𝔅l →
  subtypel E L tyl tyl' fl →
  subtype E L (union_ty UL tyl) (union_ty UL tyl') (union_mapₛ UL fl).
```

**`union_eqtype`** — field-wise type equality *(typing/union.v:749)*
```coq
Lemma union_eqtype {𝔄l 𝔅l} E L UL (tyl: typel 𝔄l)
    (tyl': typel 𝔅l) fl gl :
  syn_mty <$> 𝔄l = syn_mty <$> 𝔅l →
  eqtypel E L tyl tyl' fl gl →
  eqtype E L (union_ty UL tyl) (union_ty UL tyl') (union_mapₛ UL fl) (union_mapₛ UL gl).
```

### Arrays

**`ArrayLen`** — the length of an array is in the range of `usize` (`n < 2^64`, as rustc) *(typing/slice_ty.v:19)*
```coq
Class ArrayLen (n: nat) : Prop := array_len : (Z.of_nat n < int_modulus usize)%Z.
```

**`array_ty`** — `[ty; n]` *(typing/slice_ty.v:41)*
```coq
Definition array_ty {𝔄} (n: nat) `{!ArrayLen n} (ty: type 𝔄) : type (arrayₛ n 𝔄) :=
  struct_ty (array_lay n 𝔄) (hreplicate n ty).
```

**`array_subtype`** — elementwise subtyping *(typing/slice_ty.v:108)*
```coq
Lemma array_subtype {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} E L n `{!ArrayLen n} (ty: type 𝔄) (ty': type 𝔅) f :
  syn_layout 𝔄 = syn_layout 𝔅 →
  subtype E L ty ty' f →
  subtype E L (array_ty n ty) (array_ty n ty') (array_mapₛ n f).
```

**`array_resolve`** — elementwise resolution *(typing/slice_ty.v:91)*
```coq
Lemma array_resolve {𝔄} E L n `{!ArrayLen n} (ty: type 𝔄) Φ :
  resolve E L ty Φ →
  resolve E L (array_ty n ty) (λ al π, pforall (λ _ '(Φ, a), Φ a π) (pzip (preplicate n Φ) al)).
```

**`array_repeat`** — `[e; n]`: `e` evaluated once, then a tuple of `n` copies (a derived form) *(lang/lang.v:1480)*
```coq
Definition array_repeat (n : nat) (e : expr) : expr :=
  Let (BNamed "_r") e (MkTuple (replicate n (Var "_r"))).
```

**`type_array_repeat_copy_instr`** — `[v; n]` of a `Copy` element, any `n` (for `n = 0` the value is discarded without being dropped or resolved: it is leaked) *(typing/array.v:103)*
```coq
Lemma type_array_repeat_copy_instr {𝔄} n `{!ArrayLen n} (ty: type 𝔄) p E L I :
  Copy ty →
  typed_instr E L I
    +[p ◁ᵥ ty]
    (array_repeat n p)
    (λ v, +[v ◁ᵥ array_ty n ty])
    (λ post '-[x], post -[preplicate n x]).
```

**`type_array_repeat_one_instr`** — `[v; 1]` of any element *(typing/array.v:121)*
```coq
Lemma type_array_repeat_one_instr {𝔄} (ty: type 𝔄) p E L I :
  typed_instr E L I
    +[p ◁ᵥ ty]
    (array_repeat 1 p)
    (λ v, +[v ◁ᵥ array_ty 1 ty])
    (λ post '-[x], post -[-[x]]).
```

### Slices

`[T]` (`design_docs/layout-meta-and-slices.md`) is the first unsized type: its metadata is `LMSlice` of the element's, it has no MiniRust type (`never_mty`) and no MiniRust value, and it is reached only through pointers.

**`syn_sized`** — the sized syntactic types: all but the slices, the unsized cells (`pcellₛ lm`, `lm` unsized) and the structs with an unsized tail *(prophecy/syn_type.v:1343)*
```coq
Definition syn_sized (𝔄: syn_type) : bool := lm_sized (syn_meta 𝔄).
```

**`never_mty`** — the uninhabited MiniRust type of an unsized type *(lang/minirust.v:3934)*
```coq
Definition never_mty (a : nat) : mty := MEnum [] DInvalid (a * never_size) a.
```

**`slice_meta`** — the metadata of `[T]`: `LMSlice` of the element's (`LMInvalid` if the element is unsized) *(prophecy/syn_type.v:925)*
```coq
Definition slice_meta (lm : layout_meta) : layout_meta :=
  match lm with LMSized em => LMSlice em | _ => LMInvalid MKLen end.
```

**`slice_ty`** — `[ty]`: refined by the list of its elements *(typing/slice_ty.v:184)*
```coq
Program Definition slice_ty {𝔄} (ty: type 𝔄) : type (sliceₛ 𝔄) := …
```

**`slice_resolve`** — elementwise resolution *(typing/slice_ty.v:270)*
```coq
Lemma slice_resolve {𝔄} E L (ty: type 𝔄) Φ :
  resolve E L ty Φ →
  resolve E L (slice_ty ty) (λ xs π, Forall (λ x, Φ x π) xs).
```

**`syn_vmty`** — the value-dependent MiniRust type: the array of the elements of a slice *(prophecy/syn_type.v:1620)*
```coq
Definition syn_vmty {𝔄} (x: ~~𝔄) : mty := lm_vmty (syn_meta 𝔄) (syn_pmeta x).
```

**`pctx_sstep`** — (used by `pctx_hnsl`) the context is a slice step (`PConcatL`/`PConcatR`/`PElem`), not the hole itself *(typing/lpath.v:1226)*
```coq
Fixpoint pctx_sstep {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  match K with
  | PConcatL _ _ _ | PConcatR _ _ _ | PElem _ _ | PAsArray _ _ _ _ | PSliceAt _ _ _ _ => True
  | POpened _ _ _ K => pctx_sstep K
  | _ => False
  end.
```

**`lty_sshape`** — (used by `lty_wf` and the slice conversions) the slice place types (`SliceLty`, `ArrayLty`, `ConcatLty` of slice place types), not leaves at a slice type *(typing/lpath.v:533)*
```coq
Fixpoint lty_sshape {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | SliceLty _ | ArrayLty _ _ | SliceAtLty _ _ _ => True
  (* A nonempty part seen as an array. *)
  | AsArrayLty k _ _ _ => 0 < k
  | ConcatLty lt1 lt2 _ => lty_sshape lt1 ∧ lty_sshape lt2
  | _ => False
  end.
```

**`type_slice_len_instr`** — the length of a shared slice *(typing/slice.v:16)*
```coq
Lemma type_slice_len_instr {𝔄} κ (ty: type 𝔄) p E L I :
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (slice_ty ty)]
    (UnOp MetaOp p)
    (λ v, +[p ◁ᵥ &shr{κ} (slice_ty ty); v ◁ᵥ int_ty usize])
    (λ post '-[a], post -[a; Z.of_nat (length a.2)]).
```

**`slice_elem`** — the address of an element: `Proj 0 p` offset by `q` elements (no check) *(typing/slice.v:35)*
```coq
Definition slice_elem (p q: expr) (sz: nat) : expr :=
  BinOp OffsetOp (UnOp ThinPtrOp p) (BinOp MultOp q (MLit (VInt (Z.of_nat sz)))).
```

**`type_slice_borrow_instr`** — borrowing an element of a shared slice at a runtime index in bounds *(typing/slice.v:38)*
```coq
Lemma type_slice_borrow_instr {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) p q E L I :
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (slice_ty ty); q ◁ᵥ int_ty usize]
    (slice_elem p q (syn_bsize 𝔄))
    (λ v, +[p ◁ᵥ &shr{κ} (slice_ty ty); v ◁ᵥ &shr{κ} ty])
    (λ post '-[a; i], λ mask π, ∃ x, a.2 !! Z.to_nat i = Some x ∧
       post -[a; (a.1 +ₗ (i * syn_bsize 𝔄), x)] mask π).
```

**`type_slice_len_own_instr`** — the length of a box of a slice *(typing/slice.v:128)*
```coq
Lemma type_slice_len_own_instr {𝔄} n (ty: type 𝔄) p E L I :
  typed_instr E L I
    +[p ◁ᵥ own_ty n (slice_ty ty)]
    (UnOp MetaOp p)
    (λ v, +[p ◁ᵥ own_ty n (slice_ty ty); v ◁ᵥ int_ty usize])
    (λ post '-[a], post -[a; Z.of_nat (length a.2)]).
```

**`type_delete_own_slice_instr`** — freeing a box of a slice, its elements resolved *(typing/slice.v:150)*
```coq
Lemma type_delete_own_slice_instr {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) p Φ E L I :
  resolve E L ty Φ →
  typed_instr E L I
    +[p ◁ᵥ own_ty n (slice_ty ty)]
    (new_delete.delete
      [BinOp MultOp (UnOp MetaOp p) #(ty_bsize ty); #(ty_align ty); UnOp ThinPtrOp p])%E
    (λ _, +[])
    (λ post '-[a], λ mask π, Forall (λ x, Φ x π) a.2 → post -[] mask π).
```

**`type_slice_len_uniq_instr`** — the length of a unique borrow of a slice *(typing/slice_uniq.v:38)*
```coq
Lemma type_slice_len_uniq_instr {𝔄} κ (ty: type 𝔄) p E L I :
  typed_instr E L I
    +[p ◁ᵥ &uniq{κ} (slice_ty ty)]
    (UnOp MetaOp p)
    (λ v, +[p ◁ᵥ &uniq{κ} (slice_ty ty); v ◁ᵥ int_ty usize])
    (λ post '-[a], post -[a; Z.of_nat (length (uniq_bor_current a))]).
```

**`slice_subtype`** — slices are covariant, element-wise (`slice_mapₛ f`), for sized elements *(typing/slice_subtype.v:111)*
```coq
Lemma slice_subtype {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} E L (ty: type 𝔄) (ty': type 𝔅) f :
  subtype E L ty ty' f →
  subtype E L (slice_ty ty) (slice_ty ty') (slice_mapₛ f).
```

**`shr_ty_slice_subtype`** — `&shr [T]` is covariant (the `&shr` rule `shr_ty_subtype` takes sized referents) *(typing/slice_subtype.v:174)*
```coq
Lemma shr_ty_slice_subtype {𝔄 𝔅} `{!Sized 𝔄, !Sized 𝔅} E L κ κ' (f: 𝔄 →ₛ 𝔅) ty ty' :
  lctx_lft_incl E L κ' κ →
  subtype E L ty ty' f →
  subtype E L (&shr{κ} (slice_ty ty)) (&shr{κ'} (slice_ty ty')) (at_thin_ptr_mapₛ (slice_mapₛ f)).
```

**`tctx_subtype_shr_slice`** — retyping a `&shr [T]` value along `shr_ty_slice_subtype` *(typing/slice_subtype.v:184)*
```coq
Lemma tctx_subtype_shr_slice {𝔄 𝔅 𝔄l} `{!Sized 𝔄, !Sized 𝔅} κ κ' (ty: type 𝔄) (ty': type 𝔅)
    (f: 𝔄 →ₛ 𝔅) (T: tctx 𝔄l) p E L :
  lctx_lft_incl E L κ' κ →
  subtype E L ty ty' f →
  tctx_incl E L
    (p ◁ᵥ (&shr{κ} (slice_ty ty))%T +:: T)
    (p ◁ᵥ (&shr{κ'} (slice_ty ty'))%T +:: T)
    (λ post '(a -:: al), post ((a.1, (~~!ₛ f) <$> a.2) -:: al)).
```

### Fat pointers

Pointers to unsized types (slices, structs with an unsized tail) are fat: the address and the metadata (`ptr_meta`). Unsizing turns a pointer to a sized type into a fat pointer.

**`ptr_meta`** — the metadata of a pointer: thin, or the length of a slice *(lang/minirust.v:3959)*
```coq
Inductive ptr_meta := PMThin | PMLen (n : nat) | PMVtable (vtable : thin_ptr) (m : mty).
```

**`syn_kind`** — the pointers to a slice, or to a struct with an unsized tail (inherited from the tail), are fat *(prophecy/syn_type.v:826)*
```coq
Fixpoint syn_kind (𝔄 : syn_type) : meta_kind :=
  match 𝔄 with
  | sliceₛ _ => MKLen | pcellₛ lm => lm_kind (`lm) | uninit_lmₛ lm => lm_kind (`lm)
  | dynₛ _ => MKVtable
  | gstructₛ _ u 𝔄l => if u then default MKThin (last ((λ 𝔅, syn_kind 𝔅) <$> 𝔄l)) else MKThin
  | _ => MKThin
  end.
```

**`syn_pmeta`** — the metadata of a pointer to `x`, from the value `x` *(prophecy/syn_type.v:872)*
```coq
Fixpoint syn_pmeta {𝔄} : ~~𝔄 → ptr_meta :=
  match 𝔄 return ~~𝔄 → ptr_meta with
  | sliceₛ _ => λ xs, PMLen (length xs)
  | pcellₛ lm => λ g, pcell_pmeta (lm_kind (`lm)) g
  | uninit_lmₛ lm => ulm_pmeta (lm_kind (`lm))
  | dynₛ _ => λ x, PMVtable x.1.1.1.1 x.1.1.1.2
  | gstructₛ _ u 𝔄l => λ x,
      if u then default PMThin (last (plist_to_list (pmap (λ 𝔅 x0, @syn_pmeta 𝔅 x0) x)))
      else PMThin
  | _ => λ _, PMThin
  end.
```

**`ptr_mty`** — the MiniRust type of the raw pointers of a kind (`MPtr (PTRaw k)`) *(prophecy/syn_type.v:902)*
```coq
Definition ptr_mty (k : meta_kind) : mty := MPtr (PTRaw k).
```

**`ptr_val`** — the MiniRust value of a pointer (thin `VPtr l`, wide `VWPtr l (VMLen n)` or `VWPtr l (VMVtable vtable)`) *(prophecy/syn_type.v:915)*
```coq
Definition ptr_val (l : thin_ptr) (pm : ptr_meta) : option Value :=
  if decide (ptr_valid l) then
    match pm with
    | PMThin => Some (VPtr l)
    | PMLen n => if decide (int_in_range usize (Z.of_nat n)) then Some (ptr_value l pm) else None
    | PMVtable vtable _ => if decide (ptr_valid vtable) then Some (ptr_value l pm) else None
    end
  else None.
```

**`pm_valid`** — the metadata of a fat pointer is in the range of `usize` *(typing/type.v:990)*
```coq
Definition pm_valid (pm: ptr_meta) : Prop :=
  match pm with
  | PMThin => True
  | PMLen n => int_in_range usize (Z.of_nat n)
  | PMVtable vtable _ => ptr_valid vtable
  end.
```

**`ty_vvalid`** — the validity of a pointer to `x`: the range of its bytes and, for a slice, its metadata *(typing/type.v:1001)*
```coq
Definition ty_vvalid `{!typeG Σ} {𝔄} (ty: type 𝔄) (l: thin_ptr) (x: ~~𝔄) : Prop :=
  if syn_sized 𝔄 then ptr_valid_range l (ty_vsize ty x)
  else ptr_valid_range l (ty_vsize ty x) ∧ pm_valid (syn_pmeta x).
```

**`ty_vvalid_vsized`** — a type with a valid pointer is not a slice of unsized elements (`syn_vsized`; so the whole referent of a unique borrow can be reborrowed or shared whatever its type, `pctx_uniq_bor_ok`) *(typing/ltype.v:1606)*
```coq
Lemma ty_vvalid_vsized {𝔄} (ty: type 𝔄) l x :
  ty_vvalid ty l x →
  syn_vsized 𝔄.
```

**`Unsize`** — `Unsize ty ty' n f`: a value `x` of the sized `ty` is laid out as the value `f x` of the unsized `ty'`, of metadata `PMLen n` (§13.6) *(typing/unsize.v:26)*
```coq
Class Unsize `{!typeG Σ} {𝔄 𝔄'} (ty: type 𝔄) (ty': type 𝔄') (n: nat) (f: ~~𝔄 → ~~𝔄') : Prop := {
  unsize_sized : syn_sized 𝔄;
  unsize_len : ArrayLen n;
  unsize_pmeta x : syn_pmeta (f x) = PMLen n;
  unsize_kind : syn_kind 𝔄' = MKLen;
  unsize_vmty x : syn_vmty (f x) = syn_mty 𝔄;
  unsize_fval x : syn_fval (f x) = syn_fval x;
  unsize_align : syn_align 𝔄' = syn_align 𝔄;
  unsize_gho_own x d g tid : ty_gho_own ty' (f x) d g tid ⊣⊢ ty_gho_own ty x d g tid;
  unsize_shr κ x d g tid : ty_shr ty' κ (f x) d g tid ⊣⊢ ty_shr ty κ x d g tid;
  unsize_pers x d g tid : ty_gho_pers ty' (f x) d g tid ⊣⊢ ty_gho_pers ty x d g tid;
}.
```

**`unsize_array`** — `[T; n]` unsizes to `[T]` (`array_to_list`) *(typing/unsize.v:95)*
```coq
Global Instance unsize_array {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) :
  Unsize (array_ty n ty) (slice_ty ty) n array_to_list.
```

**`unsize_tail`** — `S<T>` unsizes to `S<U>` if the last field `T` unsizes to `U` (`plast_map f`) *(typing/unsize.v:109)*
```coq
Global Instance unsize_tail {𝔄l 𝔄 𝔄'} L (tyl: typel 𝔄l) (ty: type 𝔄) (ty': type 𝔄') n f :
  Unsize ty ty' n f →
  Unsize (tstruct_ty L (tyl h++ +[ty])) (tstruct_ty L (tyl h++ +[ty'])) n (plast_map f).
```

**`type_unsize_shr_gen_instr`** — unsizing a shared reference along `Unsize` (the fat pointer `MkTuple [p; #n]`) *(typing/unsize.v:170)*
```coq
Lemma type_unsize_shr_gen_instr {𝔄 𝔄'} κ (ty: type 𝔄) (ty': type 𝔄') n f `{!Unsize ty ty' n f}
    p E L I :
  lctx_lft_alive E L κ →
  lctx_lft_alive E L (ty_lft ty') →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} ty]
    (BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ 𝔄'))) p (MLit (VInt (Z.of_nat n))))
    (λ v, +[v ◁ᵥ &shr{κ} ty'])
    (λ post '-[a], post -[(a.1, f a.2)]).
```

**`type_unsize_own_gen_instr`** — unsizing a box along `Unsize` *(typing/unsize.v:248)*
```coq
Lemma type_unsize_own_gen_instr {𝔄 𝔄'} m (ty: type 𝔄) (ty': type 𝔄') n f `{!Unsize ty ty' n f}
    p E L I :
  m = ty_bsize ty →
  typed_instr E L I
    +[p ◁ᵥ own_ty m ty]
    (BinOp (ConstructWideOp (syn_ptr_type (boxₛ 𝔄'))) p (MLit (VInt (Z.of_nat n))))
    (λ v, +[v ◁ᵥ own_ty 0 ty'])
    (λ post '-[a], post -[(a.1, f a.2)]).
```

**`UnsizeUniq`** — `Unsize` with the way back of the final value of a unique borrow (`g`, `gπ`, `fπ`; the prophetic laws at the metadata `PMLen n`) *(typing/unsize_uniq.v:26)*
```coq
Class UnsizeUniq `{!typeG Σ} {𝔄 𝔄'} (ty: type 𝔄) (ty': type 𝔄') (n: nat) (f: ~~𝔄 → ~~𝔄')
    (g: ~~𝔄 → ~~𝔄' → ~~𝔄) (fπ: 𝔄 → 𝔄') (gπ: 𝔄 → 𝔄' → 𝔄) : Prop := {
  unsize_uniq_base : Unsize ty ty' n f;
  unsize_set d y : syn_pmeta y = PMLen n → f (g d y) = y;
  unsize_set_vπ d y π : syn_pmeta y = PMLen n → vπ (g d y) π = gπ (vπ d π) (vπ y π);
  unsize_setπ_full d d' y : sem_pmeta y = PMLen n → gπ d y = gπ d' y;
  unsize_setπ_back d y : sem_pmeta y = PMLen n → fπ (gπ d y) = y;
  (* The bytes related to an unsized value of length [n] are related to the value set back
     (see [design_docs/byte-prophecies.md]); [x] witnesses the inhabitation. *)
  unsize_pbrel (x: ~~𝔄) d y bs : sem_pmeta y = PMLen n → pbrel y bs → pbrel (gπ d y) bs;
}.
```

**`type_unsize_uniq_gen_instr`** — unsizing a unique borrow along `UnsizeUniq` (the final value of the old borrow is `fπ`-related to that of the new one, whose variable is constrained to the metadata `PMLen n`) *(typing/unsize_uniq.v:81)*
```coq
Lemma type_unsize_uniq_gen_instr {𝔄 𝔄'} κ (ty: type 𝔄) (ty': type 𝔄') n f g fπ gπ
    `{!UnsizeUniq ty ty' n f g fπ gπ} p E L I :
  lctx_lft_alive E L κ →
  lctx_lft_incl E L (ty_lft ty) (ty_lft ty') →
  typed_instr E L I
    +[p ◁ᵥ &uniq{κ} ty]
    (BinOp (ConstructWideOp (syn_ptr_type (uniq_borₛ 𝔄'))) p (MLit (VInt (Z.of_nat n))))
    (λ v, +[v ◁ᵥ &uniq{κ} ty'])
    (λ post '-[a], λ mask π, ∀ b: ~~(uniq_borₛ 𝔄'),
      uniq_bor_current b = f (uniq_bor_current a) →
      fπ (uniq_bor_future a π) = uniq_bor_future b π →
      post -[b] mask π).
```

**`type_unsize_shr_instr`** — unsizing `&shr [T; n]` to `&shr [T]` (the fat pointer is the address and the length; the `unsize_array` instance) *(typing/unsize.v:290)*
```coq
Lemma type_unsize_shr_instr {𝔄} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p E L I :
  lctx_lft_alive E L κ →
  lctx_lft_alive E L (ty_lft ty) →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (array_ty n ty)]
    (BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ (sliceₛ 𝔄)))) p (MLit (VInt (Z.of_nat n))))
    (λ v, +[v ◁ᵥ &shr{κ} (slice_ty ty)])
    (λ post '-[a], post -[(a.1, array_to_list a.2)]).
```

**`type_unsize_own_instr`** — unsizing `Box<[T; n]>` to `Box<[T]>` (`own_slice ty := own_ty 0 (slice_ty ty)`) *(typing/unsize.v:313)*
```coq
Lemma type_unsize_own_instr {𝔄} `{!Sized 𝔄} m n `{!ArrayLen n} (ty: type 𝔄) p E L I :
  m = ty_bsize (array_ty n ty) →
  typed_instr E L I
    +[p ◁ᵥ own_ty m (array_ty n ty)]
    (BinOp (ConstructWideOp (syn_ptr_type (boxₛ (sliceₛ 𝔄)))) p (MLit (VInt (Z.of_nat n))))
    (λ v, +[v ◁ᵥ own_slice ty])
    (λ post '-[a], post -[(a.1, array_to_list a.2)]).
```

**`type_unsize_own_path_instr`** — `type_unsize_own_instr` with the length given by a runtime value *(typing/unsize.v:321)*
```coq
Lemma type_unsize_own_path_instr {𝔄} `{!Sized 𝔄} m n `{!ArrayLen n} (ty: type 𝔄) p q E L I :
  m = ty_bsize (array_ty n ty) →
  typed_instr E L I
    +[p ◁ᵥ own_ty m (array_ty n ty); q ◁ᵥ int_ty usize]
    (BinOp (ConstructWideOp (syn_ptr_type (boxₛ (sliceₛ 𝔄)))) p q)
    (λ v, +[v ◁ᵥ own_slice ty])
    (λ post '-[a; i], λ mask π, i = Z.of_nat n ∧ post -[(a.1, array_to_list a.2)] mask π).
```

**`type_unsize_shr_path_instr`** — `type_unsize_shr_instr` with the length given by a runtime value *(typing/unsize.v:301)*
```coq
Lemma type_unsize_shr_path_instr {𝔄} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p q E L I :
  lctx_lft_alive E L κ →
  lctx_lft_alive E L (ty_lft ty) →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (array_ty n ty); q ◁ᵥ int_ty usize]
    (BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ (sliceₛ 𝔄)))) p q)
    (λ v, +[v ◁ᵥ &shr{κ} (slice_ty ty)])
    (λ post '-[a; i], λ mask π, i = Z.of_nat n ∧ post -[(a.1, array_to_list a.2)] mask π).
```

**`type_unsize_uniq_instr`** — unsizing `&uniq [T; n]` to `&uniq [T]` (the borrow is replaced; the final array, as a list, is the final slice: no default) *(typing/unsize_uniq.v:177)*
```coq
Lemma type_unsize_uniq_instr {𝔄} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p E L I :
  lctx_lft_alive E L κ →
  lctx_lft_incl E L (ty_lft (array_ty n ty)) (ty_lft ty) →
  typed_instr E L I
    +[p ◁ᵥ &uniq{κ} (array_ty n ty)]
    (BinOp (ConstructWideOp (syn_ptr_type (uniq_borₛ (sliceₛ 𝔄)))) p (MLit (VInt (Z.of_nat n))))
    (λ v, +[v ◁ᵥ &uniq{κ} (slice_ty ty)])
    (λ post '-[a], λ mask π, ∀ b: ~~(uniq_borₛ (sliceₛ 𝔄)),
      uniq_bor_current b = array_to_list (uniq_bor_current a) →
      parray_to_list (uniq_bor_future a π) = uniq_bor_future b π →
      post -[b] mask π).
```

**`uniq_bor_future_pmeta`** — the final value of a unique borrow in the context has the metadata of its current value (the constraint of its prophecy variable, as a hypothesis); for a slice, `uniq_bor_future_len`: the length *(typing/slice_uniq.v:72)*
```coq
Lemma uniq_bor_future_pmeta {𝔄} E L κ (ty: type 𝔄) p :
  lctx_lft_alive E L κ →
  tctx_incl E L
    +[p ◁ᵥ &uniq{κ} ty]
    +[p ◁ᵥ &uniq{κ} ty]
    (λ post '-[b], λ mask π,
      sem_pmeta (uniq_bor_future b π) = syn_pmeta (uniq_bor_current b) → post -[b] mask π).
```

**`ptr_load_expr`** — the address of the referent of a pointer stored at `e`: the load of a pointer of the metadata kind of the referent and its address (`Load Na1Ord MPtr e` for a sized referent); used by `pctx_expr` at every pointer step (`POwn`, `PUniq`, `PShr`, `PResUniq`; a box below a shared reference may point to a slice) *(typing/lpath.v:3961)*
```coq
Definition ptr_load_expr (𝔄: syn_type) (e: expr) : expr :=
  shr_root_expr 𝔄 (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e).
```

**`oroot_ok`** — the facts of the root owned pointer of a place, at the value of its pointee (the range of its value; for an unsized pointee, a valid metadata and the value-dependent alignment: that of the vtable for a trait object) *(typing/ltype.v:1650)*
```coq
Definition oroot_ok {𝔄} (l: thin_ptr) (x: ~~𝔄) : Prop :=
  ptr_valid_range l (syn_vbsize x) ∧
  (syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin ∧ pm_valid (syn_pmeta x) ∧
    thin_ptr_aligned l (mty_align (syn_vmty x)) ∧ syn_vsized 𝔄).
```

**`pctx_stail`** — the hole is on a tail path or on right parts of split slices below the first shared reference of a context (below no resolved unique borrow) *(typing/place_fat.v:1171)*
```coq
Fixpoint pctx_stail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole | PResUniq _ _ => false
  | PShr _ K => pctx_sfat K || pctx_rtail K
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | GPOwn _ _ K | PUniq _ K => pctx_stail K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_stail K
  | POpened _ _ _ _ => false
  end.
```

**`pctx_sfat`** — a tail path below a shared reference (fields only; no opened node) *(typing/place_fat.v:171)*
```coq
Fixpoint pctx_sfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | GPField _ u _ K la => u && hnilb la && pctx_sfat K
  | _ => false
  end.
```

**`pctx_rtail`** — right parts of split slices below a shared reference (sized elements, siblings of the shape of a split slice, `lty_sshapeb`) *(typing/place_fat.v:449)*
```coq
Fixpoint pctx_rtail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | @PConcatL _ _ _ 𝔄' K r _ => syn_sized 𝔄' && lty_sshapeb r && pctx_rtail K
  | @PConcatR _ _ _ 𝔄' l K _ => syn_sized 𝔄' && lty_sshapeb l && pctx_rtail K
  | _ => false
  end.
```

**`pctx_sbox`** — the whole pointee of a box at the hole of a path below the first shared reference of a context (`pctx_lown`; below no resolved unique borrow) *(typing/place_fat.v:894)*
```coq
Fixpoint pctx_sbox {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole | PResUniq _ _ | POpened _ _ _ _ => false
  | PShr _ K => pctx_lown K
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | GPOwn _ _ K | PUniq _ K => pctx_sbox K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_sbox K
  end.
```

**`pctx_lown`** — a path ending at the whole pointee of an owned pointer *(typing/place_fat.v:856)*
```coq
Fixpoint pctx_lown {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => false
  | GPOwn _ _ K => pctx_holeb K || pctx_lown K
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K | PShr _ K
  | PResUniq _ K | POpened _ _ _ K => pctx_lown K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_lown K
  end.
```

**`rptr_ty`** — `rptr_ty k`: a raw pointer of metadata kind `k` (`rptrₛ k`: the address and the metadata), owning nothing *(typing/rptr.v:29)*
```coq
Program Definition rptr_ty (k: meta_kind) : type (rptrₛ k) := …
```

**`type_unsize_rptr_instr`** — unsizing a thin raw pointer to a fat one (with a length in the range of `usize`) *(typing/rptr.v:73)*
```coq
Lemma type_unsize_rptr_instr (n: nat) p E L I :
  int_in_range usize (Z.of_nat n) →
  typed_instr E L I
    +[p ◁ᵥ ptr_ty]
    (BinOp (ConstructWideOp (PTRaw MKLen)) p (MLit (VInt (Z.of_nat n))))
    (λ v, +[v ◁ᵥ rptr_ty MKLen])
    (λ post '-[l], post -[(l, PMLen n)]).
```

**`type_rptr_len_instr`** — the length of a fat raw pointer *(typing/rptr.v:89)*
```coq
Lemma type_rptr_len_instr p E L I :
  typed_instr E L I
    +[p ◁ᵥ rptr_ty MKLen]
    (UnOp MetaOp p)
    (λ v, +[p ◁ᵥ rptr_ty MKLen; v ◁ᵥ int_ty usize])
    (λ post '-[x], post -[x; Z.of_nat (pm_len x.2)]).
```

**`typed_pptr_from_own_slice`** — a box of a slice gives a fat raw pointer and the permission of the slice *(typing/rptr.v:106)*
```coq
Lemma typed_pptr_from_own_slice {𝔄} n (p : path) (ty : type 𝔄) E L I :
  typed_instr E L I
    +[p ◁ᵥ own_ty n (slice_ty ty)]
    GhostOp
    (λ v, +[p ◁ᵥ rptr_ty MKLen; v ◁ᵥ points_to_ty (slice_ty ty)])
    (λ post '-[((l, bs), xs)], λ mask π, post -[(l, PMLen (length xs)); ((l, bs), xs)] mask π).
```

**`typed_pptr_to_own_slice`** — a fat raw pointer and the permission of a slice give back the box *(typing/rptr.v:127)*
```coq
Lemma typed_pptr_to_own_slice {𝔄} (perm ptr : path) (ty : type 𝔄) E L I :
  typed_instr E L I
    +[ptr ◁ᵥ rptr_ty MKLen; perm ◁ᵥ points_to_ty (slice_ty ty)]
    (PPtr2Own [ptr; perm])
    (λ v, +[v ◁ᵥ own_slice ty])
    (λ post '-[(l, pm); ((l', bs), xs)], λ mask π,
       l = l' ∧ pm = PMLen (length xs) ∧ post -[((l, bs), xs)] mask π).
```

**`typed_pptr_borrow_slice`** — a fat raw pointer and a shared borrow of the permission of a slice give `&shr [T]` *(typing/rptr.v:175)*
```coq
Lemma typed_pptr_borrow_slice {𝔄} κ (ptr perm_ref : path) (ty : type 𝔄) E L I :
  typed_instr E L I
    +[ptr ◁ᵥ rptr_ty MKLen; perm_ref ◁ᵥ &shr{κ} (points_to_ty (slice_ty ty))]
    (PPtrBorrow [ptr; perm_ref])
    (λ v, +[v ◁ᵥ &shr{κ} (slice_ty ty)])
    (λ post '-[(l, pm); (cl, ((l', _), xs))], λ mask π,
      l = l' ∧ pm = PMLen (length xs) ∧ post -[(l, xs)] mask π).
```

**`typed_pptr_borrow_mut_slice`** — a fat raw pointer and a unique borrow of the permission of a slice give `&uniq [T]` (precondition: address, length, validity) *(typing/rptr.v:213)*
```coq
Lemma typed_pptr_borrow_mut_slice {𝔄} κ (ptr perm_ref : path) (ty : type 𝔄) E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[ptr ◁ᵥ rptr_ty MKLen; perm_ref ◁ᵥ &uniq{κ} (points_to_ty (slice_ty ty))]
    (PPtrMutBorrow [ptr; perm_ref])
    (λ v, +[v ◁ᵥ &uniq{κ} (slice_ty ty)])
    (λ post '-[(l, pm); bor], λ mask π, let '(cl, ((l', _), xs), ξi, d, g, idx) := bor in
      l = l' ∧ pm = PMLen (length xs) ∧ ty_vvalid (slice_ty ty) l xs ∧
      ∀ bor': ~~(uniq_borₛ (sliceₛ 𝔄)), uniq_bor_current bor' = xs → uniq_bor_thin_ptr bor' = l →
      uniq_bor_future bor π = ((l, uniq_bor_fbytes bor' π), uniq_bor_future bor' π) →
      post -[bor'] mask π).
```

**`tctx_ptr_to_rptr`** — a thin `ptr_ty` is a `rptr_ty MKThin` *(typing/rptr.v:150)*
```coq
Lemma tctx_ptr_to_rptr p E L :
  tctx_incl E L
    +[p ◁ᵥ ptr_ty]
    +[p ◁ᵥ rptr_ty MKThin]
    (λ post '-[l], post -[(l, PMThin)]).
```

**`tctx_rptr_to_ptr`** — and back *(typing/rptr.v:162)*
```coq
Lemma tctx_rptr_to_ptr p E L :
  tctx_incl E L
    +[p ◁ᵥ rptr_ty MKThin]
    +[p ◁ᵥ ptr_ty]
    (λ post '-[x], post -[x.1]).
```

### Structs with an unsized tail

`struct S { .., data: [T] }` (`design_docs/layout-meta-and-slices.md`, §11): MiniRust's `Type::Tuple` with an `unsized_field`. Its head is laid out by a head layout, its tail at the end of the head rounded up to the tail's alignment; a pointer to it has the metadata of its tail. It is `tstructₛ L 𝔄l = gstructₛ L true 𝔄l` (§13): the tail is the last field, the value is the `plist` of the fields, `L` is the head layout (a `struct_layout`); a sized last field gives the sized instance `S<T>`. Its owned and shared places use the generic place rules (§13.4): the field step `GPField L true lb K la` (the tail is `GPField L true lb K +[]`), below `Box<S>` (stepwise: `tctx_unfold_oplace_tstruct`, `tctx_oplace_tstruct_tail_to_slice`) and `&S` (the shared views); its unique places too: `&mut S` is the place of its referent (`type_unfold_vplace_tstruct_instr`, `type_tstruct_tail_to_slice_instr`), whose head fields and tail elements are siblings folded back for the lender at the root of its referent (`lty_uok`, at `URoot`/`UTail`).

**`hl_tail_offset`** — the offset of the tail: the end of the head rounded up to the tail's alignment *(lang/minirust.v:3074)*
```coq
Definition hl_tail_offset (H : struct_layout) (ta : nat) : nat := align_up H.(sl_size) ta.
```

**`tail_sized_layout`** — the layout of the struct with a sized tail (MiniRust's `full_size_and_align`) *(lang/minirust.v:3081)*
```coq
Definition tail_sized_layout (H : struct_layout) (mt : mty) : struct_layout :=
  SL (H.(sl_offsets) ++ [hl_tail_offset H (mty_align mt)])
     (align_up (hl_tail_offset H (mty_align mt) + mty_size mt) (hl_full_align H (mty_align mt)))
     (hl_full_align H (mty_align mt)).
```

**`struct_hlay`** — the effective head layout (the `repr(C)` head `c_hlayout` if ill formed, `sl_hwf`) *(lang/minirust.v:3095)*
```coq
Definition struct_hlay (H : struct_layout) (ms : list mty) : struct_layout :=
  if decide (sl_hwf H ms) then H else c_hlayout ms.
```

**`layout_meta`** — the layout metadata: sized, slice, struct with an unsized tail (`LMTail`), invalid (with the kind of its pointers) *(lang/minirust.v:3984)*
```coq
Inductive layout_meta :=
| LMSized (sm : sized_meta)
| LMSlice (em : sized_meta)
| LMTail (H : struct_layout) (hms : list mty) (tm : layout_meta)
| LMInvalid (k : meta_kind)
| LMDyn (u : bool).
```

**`lm_kind`** — the kind of the pointers to a type of a metadata *(lang/minirust.v:4068)*
```coq
Fixpoint lm_kind (lm : layout_meta) : meta_kind :=
  match lm with
  | LMSized _ => MKThin | LMSlice _ => MKLen | LMTail _ _ tm => lm_kind tm | LMInvalid k => k
  | LMDyn _ => MKVtable
  end.
```

**`gtail_meta`** — the metadata of `tstructₛ L 𝔄l`: `LMTail` for an unsized last field, the sized struct at `tail_sized_layout` for a sized one *(prophecy/syn_type.v:946)*
```coq
Definition gtail_meta (L : struct_layout) (lms : list layout_meta) : layout_meta :=
  let hms := lm_mty <$> removelast lms in
  match last lms with
  | Some (LMSized sm) =>
      struct_meta (tail_sized_layout (struct_hlay L hms) sm.(sm_mty)) (lm_mty <$> lms)
        (lm_cells <$> lms) (lm_pbytes <$> lms)
  | Some tm => LMTail (struct_hlay L hms) hms tm
  | None => struct_meta L [] [] []
  end.
```

**`lm_vmty`** — the value-dependent MiniRust type of a metadata (recursive through `LMTail`) *(lang/minirust.v:4085)*
```coq
Fixpoint lm_vmty (lm : layout_meta) (pm : ptr_meta) : mty :=
  match lm with
  | LMSized sm => sm.(sm_mty)
  | LMSlice em => if pm is PMLen n then array_mty em.(sm_mty) n else lm_mty lm
  | LMTail H hms tm =>
      sl_mty (tail_sized_layout H (lm_vmty tm pm)) (hms ++ [lm_vmty tm pm])
  | LMInvalid _ => lm_mty lm
  | LMDyn u => if pm is PMVtable _ m then (if u then pad_mty (vtable_mty m) else vtable_mty m) else lm_mty lm
  end.
```

**`vtable_mty`** — the MiniRust type of the concrete value of a trait object: its ghost MiniRust type if well formed *(lang/minirust.v:4083)*
```coq
Definition vtable_mty (m : mty) : mty := if mty_wfb m then m else never_mty 1.
```

**`tstruct_of_inst`** — the value of `S<[T]>` of a value of `S<[T; n]>` (the last component converted) *(typing/tstruct_ty.v:82)*
```coq
Definition tstruct_of_inst {𝔄l 𝔅 n} : plist (~~) (𝔄l ++ [arrayₛ n 𝔅]) → plist (~~) (𝔄l ++ [sliceₛ 𝔅]) :=
  plast_map (X:=arrayₛ n 𝔅) (Y:=sliceₛ 𝔅) array_to_list.
```

**`type_delete_own_tstruct_instr`** — freeing a box of a struct with a slice tail, at MiniRust's `ComputeSize` (`SizeOfOp (LSTail ..)`) of its metadata *(typing/tstruct.v:83)*
```coq
Lemma type_delete_own_tstruct_instr {𝔄l 𝔅} `{!Sized 𝔅} n H (tyl: typel 𝔄l) (ty: type 𝔅) p Φ E L I :
  resolve E L (tstruct_ty H (tyl h++ +[slice_ty ty])) Φ →
  typed_instr E L I
    +[p ◁ᵥ own_ty n (tstruct_ty H (tyl h++ +[slice_ty ty]))]
    (new_delete.delete
      [UnOp (SizeOfOp (LSTail (tstruct_lay H 𝔄l) (LSSlice (ty_bsize ty) (ty_align ty))))
      (UnOp MetaOp p);
      #(ty_align (tstruct_ty H (tyl h++ +[slice_ty ty]))); UnOp ThinPtrOp p])%E
    (λ _, +[])
    (λ post '-[a], λ mask π, Φ a.2 π → post -[] mask π).
```

### Functions

**`fn`** — function types `fn<p>(E; ity, ..) → oty` (`fn↯` may unwind), with a predicate transformer spec; `fn<p>(live κs; E; ity, ..) → oty`: only the lifetimes `κs` are live, the other lifetimes of the types may dangle *(typing/function.v:125)*
```coq
Program Definition fn {ℭ} (u: bool) (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
  : type (exec_funₛ ℭ) := …
```

**`fn_params`** — the parameters of a function type: the extra assumptions `fp_E_ex ϝ`, the argument and result types, and `fp_live`: `None` (`FP`) for the implied bounds of the types, `Some κs` (`FPlive`) for only `ϝ ⊑ κ`, `κ ∈ κs` *(typing/function.v:49)*
```coq
Record fn_params :=
  FPg {
    fp_E_ex: lft → elctx;
    fp_ityl: typel 𝔄l;
    fp_oty: type 𝔅;
    fp_atomic_state: invctx_atomic_state;
    fp_live: option (list lft)
  }.
```

**`FP`** — a function type with the implied bounds (`FPg … None`) *(typing/function.v:88)*
```coq
Notation FP E ityl oty st := (FPg E ityl oty st None).
```

**`fp_E`** — the external lifetime context of a function body (for the function lifetime `ϝ`), which a caller proves (`type_call`): with a live list, no fact about the other lifetimes of the types *(typing/function.v:62)*
```coq
Definition fp_E (fp: fn_params) ϝ : elctx :=
  fp.(fp_E_ex) ϝ ++
  match fp.(fp_live) with
  | None => tyl_E fp.(fp_ityl) ++ tyl_outlives_E fp.(fp_ityl) ϝ ++
            fp.(fp_oty).(ty_E) ++ ty_outlives_E fp.(fp_oty) ϝ
  | Some κs => (λ κ, ϝ ⊑ₑ κ) <$> κs
  end.
```

**`fn_spec_opt`** — a two-postcondition spec (return, unwind) as a transformer on `option` of the result *(typing/function.v:99)*
```coq
Definition fn_spec_opt {𝔄l 𝔅} (spec: pred' (~~𝔅) → (Mask → proph_asn → Prop) → predl 𝔄l)
  : predl_trans' 𝔄l (optionₛ 𝔅) := …
```

**`fn_cctx`** — the continuations of a function body: return, and unwind if it may unwind *(typing/function.v:105)*
```coq
Definition fn_cctx `{!typeG Σ} {𝔅} (u: bool) (ϝ: lft) (I: invctx) (oty: type 𝔅) (k ku: val)
  : cctx (optionₛ 𝔅) := …
```

**`type_call`** — call a function that does not unwind *(typing/function.v:366)*
```coq
Lemma type_call {A 𝔄l 𝔅 ℭl 𝔇l 𝔈l 𝔉 ℭ} x (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
    p ql ql' (k: val) (ku: expr) trx trk tri E L (C: cctx 𝔉) Il ϝ' (T: tctx ℭl)
    (T': tctx 𝔇l) (Tk: vec val 1 → tctx 𝔈l) :
  AsVal ku →
  IntoPlistc ql ql' →
  Forall (lctx_lft_alive E L) L.*1.*1 →
  lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) →
  tctx_extract_ctx E L (p ◁ᶠ fn false fp spec +::
    hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql') T T' trx →
  (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)) →
  k ◁cont{L, (InvCtx Il ϝ' (fp_atomic_state (fp x))), Tk} trk ∈ C →
  (∀ret: val, tctx_incl E L (ret ◁ᵥ (fp x).(fp_oty) +:: T') (Tk [#ret]) tri) →
  ⊢ typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C
      T
      (call: p ql → k ⇝ ku)
      (trx ∘
        (λ post '(trp -:: adl), λ mask π,
        let '(al, dl) := psep adl in
        (spec trp.2) (λ (b: ~~ 𝔅) mask π, tri (trk post) (b -:: dl) mask π) (λ _ _, False%type)
        al mask π)).
```

**`type_call_unwind`** — call a function that may unwind, with an unwind continuation *(typing/function.v:401)*
```coq
Lemma type_call_unwind {A 𝔄l 𝔅 ℭl 𝔇l 𝔈l 𝔊l 𝔉 ℭ} x (fp: A → fn_params 𝔄l 𝔅)
    (spec: fn_spec 𝔄l 𝔅 ℭ) p ql ql' (k ku: val) trx trk tri trku triu E L (C: cctx 𝔉)
    Il ϝ' (T: tctx ℭl) (T': tctx 𝔇l) (Tk: vec val 1 → tctx 𝔈l) (Tku: vec val 0 → tctx 𝔊l) :
  IntoPlistc ql ql' →
  Forall (lctx_lft_alive E L) L.*1.*1 →
  lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) →
  tctx_extract_ctx E L (p ◁ᶠ fn true fp spec +::
    hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql') T T' trx →
  (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)) →
  k ◁cont{L, (InvCtx Il ϝ' (fp_atomic_state (fp x))), Tk} trk ∈ C →
  (∀ret: val, tctx_incl E L (ret ◁ᵥ (fp x).(fp_oty) +:: T') (Tk [#ret]) tri) →
  ku ◁cont{L, (InvCtx Il ϝ' (fp_atomic_state (fp x))), Tku} trku ∈ C →
  tctx_incl E L T' (Tku [#]) triu →
  ⊢ typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C
      T
      (call: p ql → k ⇝ ku)
      (trx ∘
        (λ post '(trp -:: adl), λ mask π,
        let '(al, dl) := psep adl in
        (spec trp.2) (λ (b: ~~ 𝔅) mask π, tri (trk post) (b -:: dl) mask π)
        (λ mask π, triu (trku post) dl mask π) al mask π)).
```

**`type_fn`** — type a (non-recursive) function literal *(typing/function.v:506)*
```coq
Lemma type_fn {A 𝔄l 𝔅 ℭ} u tr (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) e bl bl'
    `{!IntoPlistc bl bl', !Closed ("return" :: "unwind" :: bl +b+ []) e} :
  (∀x ϝ k ku (wl: plistc _ 𝔄l),
      ⊢ typed_body (fp_E (fp x) ϝ) [ϝ ⊑ₗ []] (InvCtx [] ϝ (fp_atomic_state (fp x)))
          (fn_cctx u ϝ (InvCtx [] ϝ (fp_atomic_state (fp x))) (fp x).(fp_oty) k ku)
          (hzip_with (λ _ ty (v: val), v ◁ᵥ ty) (fp x).(fp_ityl) wl)
          (subst "return" k $ subst "unwind" ku $ subst_plv bl' wl e)
          (fn_spec_opt (spec tr))) →
  typed_val (fn: bl := e)%V (fn u fp spec) (RecV <> ("return" :: "unwind" :: bl)%binder e, tr).
```

**`type_arg_local`** — MiniRust's calling convention, callee side: the local of an argument (`create_frame`: `StorageLive` of the local and the store of the argument value at its type), from the argument value to an owned place *(typing/call_conv.v:39)*
```coq
Lemma type_arg_local {𝔄 𝔅l ℭ} E L I (C: cctx ℭ) (T: tctx 𝔅l) (ty: type 𝔄) n a
    (va: val) (xb: string) e tr :
  (0 < n)%nat →
  int_in_range isize n →
  is_pow2 a →
  Nat.divide a n →
  ty_bsize ty = n →
  ty_align ty = a →
  syn_kind 𝔄 = MKThin →
  Closed (xb :b: []) e →
  (∀ vx: val, typed_body E L I C (vx ◁ₗown{n} OfTy ty +:: T) (subst xb vx e) tr) -∗
  typed_body E L I C
    (va ◁ᵥ ty +:: T)
    (let: xb := storage_live n a in pe_addr (PEAt xb) <-{ty_mty ty} va;; e)
    (λ post '(b -:: xl) mask π, ∀ l fb, syn_sbytes b fb →
      tr post ((((l, list_inserts 0 fb (replicate n (inr Uninit))), b), []) -:: xl) mask π)%type.
```

**`type_letcall_place`** — MiniRust's calling convention, caller side, for one argument: the argument read from a place (`eval_argument` of a `ByValue` load), the call (`type_letcall`), the result written into a place (the store into the return place on `Return`) *(typing/call_conv.v:85)*
```coq
Lemma type_letcall_place {A 𝔄 𝔅 ℭ 𝔄p 𝔅d 𝔄d 𝔄d' ℭl 𝔈} (x: A) (fp: A → fn_params [𝔄] 𝔅)
    (spec: fn_spec [𝔄] 𝔅 ℭ) (ty: type 𝔄) (vf p d: path) (K: pctx 𝔄 𝔄p) `{!PctxVRoot K}
    (lt: lty 𝔄) κs (Kd: pctx 𝔅d 𝔄d) `{!PctxNoShr Kd, !PctxVRoot Kd} (ltd: lty 𝔅d)
    (Kd': pctx 𝔅 𝔄d') fd Φ Il ϝ' (T: tctx ℭl) e tr E L (C: cctx 𝔈) :
  (fp x).(fp_ityl) = +[ty] →
  pctx_rleaf K lt ty κs →
  Copy ty →
  lctx_lft_alive E L (ty_lft ty) →
  lctx_lft_alive E L (pctx_lft K ⊓ κs) →
  Forall (lctx_lft_alive E L) L.*1.*1 →
  lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) →
  (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)) →
  pctx_wty Kd ltd (fp x).(fp_oty) Kd' fd →
  lty_wres E L ltd Φ →
  lctx_lft_alive E L (pctx_lft Kd) →
  Closed [] vf →
  pctx_pclosed K →
  Closed [] p →
  pctx_pclosed Kd →
  Closed [] d →
  Closed [] e →
  typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C
    (d ◁ₗ pctx_plug Kd' (OfTy (fp x).(fp_oty)) +:: p ◁ₗ pctx_plug K lt +:: T) e tr -∗
  typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C
    (p ◁ₗ pctx_plug K lt +:: vf ◁ᶠ fn false fp spec +:: d ◁ₗ pctx_plug Kd ltd +:: T)
    (let: "_a" := !ᶜ{ty_mty ty} (pctx_vexpr K p) in
      letcall: "_v" := vf ["_a"] in
      pctx_vexpr Kd d <-{ty_mty (fp x).(fp_oty)} "_v";; e)
    (λ post '(xp -:: xf -:: xd -:: xl) mask π,
      spec xf.2 (λ b mask π, Φ (pctx_get Kd xd.1) π → ∀ fb, syn_sbytes b fb →
          tr post ((pctx_bset Kd' (fd xd.1 b) 0 fb, xd.2) -:: xp -:: xl) mask π)
        (λ _ _, False) -[pctx_get K xp.1] mask π)%type.
```

**`fn_subtype_E`** — a function whose body context is satisfied by the body context of another (e.g. a live list against the implied bounds) is a subtype of it *(typing/function.v:550)*
```coq
Lemma fn_subtype_E {A 𝔄l 𝔅 ℭ} u (fp fp': A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) E L :
  (∀y, (fp' y).(fp_ityl) = (fp y).(fp_ityl) ∧ (fp' y).(fp_oty) = (fp y).(fp_oty) ∧
       (fp' y).(fp_atomic_state) = (fp y).(fp_atomic_state)) →
  (∀y ϝ, elctx_sat (fp_E (fp' y) ϝ) [] (fp_E (fp y) ϝ)) →
  subtype E L (fn u fp spec) (fn u fp' spec) idₛ.
```

**`tctx_fn_weaken_E`** — the same for a function value in the context *(typing/function.v:562)*
```coq
Lemma tctx_fn_weaken_E {A 𝔄l 𝔅 ℭ} u (fp fp': A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
    E L p :
  (∀y, (fp' y).(fp_ityl) = (fp y).(fp_ityl) ∧ (fp' y).(fp_oty) = (fp y).(fp_oty) ∧
       (fp' y).(fp_atomic_state) = (fp y).(fp_atomic_state)) →
  (∀y ϝ, elctx_sat (fp_E (fp' y) ϝ) [] (fp_E (fp y) ϝ)) →
  tctx_incl E L
    +[p ◁ᶠ fn u fp spec]
    +[p ◁ᶠ fn u fp' spec]
    (λ post '-[x], post -[x]).
```

**`fn_unwind_subtype`** — a function that does not unwind is one that may unwind (`fn false ≤ fn true`), for a specification that implies its own *(typing/function.v:600)*
```coq
Lemma fn_unwind_subtype {A 𝔄l 𝔅 ℭ} (fp: A → fn_params 𝔄l 𝔅) (spec spec': fn_spec 𝔄l 𝔅 ℭ)
    E L :
  (∀ c post post_u al mask π, spec' c post post_u al mask π → spec c post post_u al mask π) →
  subtype E L (fn false fp spec) (fn true fp spec') idₛ.
```

**`typed_val_fn_unwind`** — the same for a function value *(typing/function.v:611)*
```coq
Lemma typed_val_fn_unwind {A 𝔄l 𝔅 ℭ} (fp: A → fn_params 𝔄l 𝔅) (spec spec': fn_spec 𝔄l 𝔅 ℭ)
    v a :
  (∀ c post post_u al mask π, spec' c post post_u al mask π → spec c post post_u al mask π) →
  typed_val v (fn false fp spec) a →
  typed_val v (fn true fp spec') a.
```

### Function pointers

**`fn_ptr_ty`** — `fn_ptr_ty fty`: a pointer to a function allocation whose closure has the function type `fty` (`at_thin_ptrₛ (exec_funₛ ℭ)`: the location, the closure and the function value); owns `l ↦ᶠ fx.1` and the function *(typing/fn_ptr.v:31)*
```coq
Program Definition fn_ptr_ty {ℭ} (fty: type (exec_funₛ ℭ)) : type (at_thin_ptrₛ (exec_funₛ ℭ)) := …
```

**`type_fn_alloc_instr`** — `&ᶠ p`: a function `p ◁ᶠ fn ..` becomes a new function pointer (at a demonic location); the function stays *(typing/fn_ptr.v:95)*
```coq
Lemma type_fn_alloc_instr {A 𝔄l 𝔅 ℭ} u (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ)
    p E L I :
  typed_instr E L I
    +[p ◁ᶠ fn u fp spec]
    (FnAlloc p)
    (λ v, +[v ◁ᵥ fn_ptr_ty (fn u fp spec); p ◁ᶠ fn u fp spec])
    (λ post '-[fx], λ mask π, ∀ l, post -[(l, fx); fx] mask π).
```

**`type_fn_load_instr`** — `f :=ᶠ *p`: from `p ◁ᵥ fn_ptr_ty fty` to `f ◁ᶠ fty` (the pointer stays) *(typing/fn_ptr.v:122)*
```coq
Lemma type_fn_load_instr {ℭ} (fty: type (exec_funₛ ℭ)) p E L I :
  typed_instr E L I
    +[p ◁ᵥ fn_ptr_ty fty]
    (FnLoad p)
    (λ f, +[f ◁ᶠ fty; p ◁ᵥ fn_ptr_ty fty])
    (λ post '-[x], post -[x.2; x]).
```

**`type_letcall_ptr`** — a call through a function pointer (`letcallptr:`), with the specification of the pointee at its function value *(typing/fn_ptr.v:171)*
```coq
Lemma type_letcall_ptr {A 𝔄l 𝔅 ℭ ℭl 𝔇l 𝔈} x (fp: A → fn_params 𝔄l 𝔅)
    (spec: fn_spec 𝔄l 𝔅 ℭ) p ql ql' Il ϝ' (T: tctx ℭl) (T': tctx 𝔇l) b e trx tr E L
    (C: cctx 𝔈) `{!IntoPlistc ql ql', !Closed (b :b: []) e} :
  TCForall (Closed []) ql →
  Forall (lctx_lft_alive E L) L.*1.*1 →
  lctx_ictx_alive E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) →
  tctx_extract_ctx E L (p ◁ᵥ fn_ptr_ty (fn false fp spec) +::
    hzip_with (λ _ ty q, q ◁ᵥ ty) (fp x).(fp_ityl) ql') T T' trx →
  (∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)) →
  (∀ret: val, typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C
    (ret ◁ᵥ (fp x).(fp_oty) +:: T') (subst' b ret e) tr) -∗
  typed_body E L (InvCtx Il ϝ' (fp_atomic_state (fp x))) C
    T
    (letcallptr: b := p ql in e)
    (trx ∘ (λ post '(trp -:: adl) mask π,
      let '(al, dl) := psep adl in
        (spec trp.2.2) (λ b mask π, tr post (b -:: dl) mask π) (λ _ _, False%type)
          al mask π)).
```

**`type_fn_ptr_eq_instr`** — two function pointers are equal iff they are the same allocation *(typing/fn_ptr.v:152)*
```coq
Lemma type_fn_ptr_eq_instr {ℭ} (fty: type (exec_funₛ ℭ)) p1 p2 E L I :
  typed_instr E L I
    +[p1 ◁ᵥ fn_ptr_ty fty; p2 ◁ᵥ fn_ptr_ty fty]
    (p1 = p2)
    (λ v, +[v ◁ᵥ bool_ty])
    (λ post '-[x1; x2], post -[bool_decide (x1.1 = x2.1)]).
```

**`tctx_fn_ptr_to_ptr`** — a function pointer is a raw pointer `ptr_ty` (for comparisons of addresses and transmutes) *(typing/fn_ptr.v:139)*
```coq
Lemma tctx_fn_ptr_to_ptr {ℭ} (fty: type (exec_funₛ ℭ)) p E L :
  tctx_incl E L
    +[p ◁ᵥ fn_ptr_ty fty]
    +[p ◁ᵥ ptr_ty]
    (λ post '-[x], post -[x.1]).
```

**`fn_ptr_subtype`** — covariance: a subtyping of function types by a map that keeps the closure is a subtyping of function pointers (`at_thin_ptr_mapₛ f`) *(typing/fn_ptr.v:241)*
```coq
Lemma fn_ptr_subtype {ℭ ℭ'} (fty: type (exec_funₛ ℭ)) (fty': type (exec_funₛ ℭ'))
    (f: exec_funₛ ℭ →ₛ exec_funₛ ℭ') E L :
  (∀x, (f ~~$ₛ x).1 = x.1) →
  subtype E L fty fty' f →
  subtype E L (fn_ptr_ty fty) (fn_ptr_ty fty') (at_thin_ptr_mapₛ f).
```

**`fn_ptr_eqtype`** — the same for type equality *(typing/fn_ptr.v:247)*
```coq
Lemma fn_ptr_eqtype {ℭ ℭ'} (fty: type (exec_funₛ ℭ)) (fty': type (exec_funₛ ℭ'))
    (f: exec_funₛ ℭ →ₛ exec_funₛ ℭ') (g: exec_funₛ ℭ' →ₛ exec_funₛ ℭ) E L :
  (∀x, (f ~~$ₛ x).1 = x.1) →
  (∀x, (g ~~$ₛ x).1 = x.1) →
  eqtype E L fty fty' f g →
  eqtype E L (fn_ptr_ty fty) (fn_ptr_ty fty') (at_thin_ptr_mapₛ f) (at_thin_ptr_mapₛ g).
```

**`fn_ptr_subtype_id`** — covariance at `idₛ` (e.g. with `fn_subtype_E`) *(typing/fn_ptr.v:254)*
```coq
Lemma fn_ptr_subtype_id {ℭ} (fty fty': type (exec_funₛ ℭ)) E L :
  subtype E L fty fty' idₛ →
  subtype E L (fn_ptr_ty fty) (fn_ptr_ty fty') idₛ.
```

**`fn_ptr_eqtype_id`** — the same for type equality at `idₛ` *(typing/fn_ptr.v:258)*
```coq
Lemma fn_ptr_eqtype_id {ℭ} (fty fty': type (exec_funₛ ℭ)) E L :
  eqtype E L fty fty' idₛ idₛ →
  eqtype E L (fn_ptr_ty fty) (fn_ptr_ty fty') idₛ idₛ.
```

**`tctx_fn_ptr_subtype`** — `fn_ptr_subtype` for a function pointer in the context *(typing/fn_ptr.v:263)*
```coq
Lemma tctx_fn_ptr_subtype {ℭ ℭ' 𝔄l} (fty: type (exec_funₛ ℭ)) (fty': type (exec_funₛ ℭ'))
    (f: exec_funₛ ℭ →ₛ exec_funₛ ℭ') (T: tctx 𝔄l) p E L :
  (∀x, (f ~~$ₛ x).1 = x.1) →
  subtype E L fty fty' f →
  tctx_incl E L
    (p ◁ᵥ fn_ptr_ty fty +:: T)
    (p ◁ᵥ fn_ptr_ty fty' +:: T)
    (λ post '(a -:: al), post (at_thin_ptr_mapₛ f ~~$ₛ a -:: al)).
```

### Trait objects

`dyn Tr + 'α` (`design_docs/vtables.md`): a trait is a list of method signatures over a model type `𝔐` (`trait_spec`); an impl is a sized type `ty : type ℭ` with a view `vw : ℭ →ₛ 𝔐`. The value of a trait object is its metadata (the vtable pointer and the concrete MiniRust type), the fancy value and the depth of the concrete value, and its model (`dyn_model`); specifications see the model only. A vtable (`VtableAlloc`, MiniRust's `Constant::VTablePointer`) holds the size, the alignment and the method pointers of an impl and pins the impl (`vtable_pin`). A value whose metadata (outside pointers) is that of a trait object owns its vtable (`syn_vtables`, `syn_vtable_own`, the law `ty_gho_pers_vtable` of `type`).

**`pm_vtables`** — the trait-object metadata of a pointer metadata *(prophecy/syn_type.v:888)*
```coq
Definition pm_vtables (pm : ptr_meta) : list (thin_ptr * mty) := if pm is PMVtable vtable m then [(vtable, m)] else [].
```

**`syn_vtables`** — the trait-object metadata of a value outside pointers: trait objects, uninitialized memory and cells of the layout of a trait object, the fields of structs *(prophecy/syn_type.v:890)*
```coq
Fixpoint syn_vtables {𝔄} : ~~𝔄 → list (thin_ptr * mty) :=
  match 𝔄 return ~~𝔄 → list (thin_ptr * mty) with
  | pcellₛ lm => λ g, pm_vtables (pcell_pmeta (lm_kind (`lm)) g)
  | uninit_lmₛ lm => λ x, pm_vtables (ulm_pmeta (lm_kind (`lm)) x)
  | dynₛ _ => λ x, [(x.1.1.1.1, x.1.1.1.2)]
  | xprodₛ 𝔄l => λ x, concat (plist_to_list (pmap (λ 𝔅 x0, @syn_vtables 𝔅 x0) x))
  | gstructₛ _ _ 𝔄l => λ x, concat (plist_to_list (pmap (λ 𝔅 x0, @syn_vtables 𝔅 x0) x))
  | _ => λ _, []
  end.
```

**`vtable_own`** — the vtable of a trait-object metadata `(vtable, m)`: `m` well formed, a vtable of its size and alignment at `vtable` *(typing/type.v:601)*
```coq
Definition vtable_own `{!typeG Σ} (vm: thin_ptr * mty) : iProp Σ :=
  ⌜mty_wf vm.2⌝ ∗ ∃ ps, vm.1 ↦ᵛᵗ VTable (mty_size vm.2) (mty_align vm.2) ps.
```

**`syn_vtable_own`** — the vtables of the trait-object metadata of a value (the persistent predicate of every type owns them, `ty_gho_pers_vtable`) *(typing/type.v:603)*
```coq
Definition syn_vtable_own `{!typeG Σ} {𝔄} (x: ~~𝔄) : iProp Σ := [∗ list] vm ∈ syn_vtables x, vtable_own vm.
```

**`recv`** — the receiver of a method: `&self` or `&mut self` *(typing/dyn.v:56)*
```coq
Inductive recv := RShr | RUniq.
```

**`recv_arg`** — the receiver as seen by a specification: the model, and for `&mut self` also the final model *(typing/dyn.v:64)*
```coq
Definition recv_arg (r: recv) 𝔐 : Type :=
  match r with RShr => ~~𝔐 | RUniq => ~~𝔐 * (proph_asn → 𝔐) end.
```

**`recv_synty`** — the syntactic type of the receiver of a method *(typing/dyn.v:59)*
```coq
Definition recv_synty (r: recv) ℭ : syn_type :=
  match r with RShr => at_thin_ptrₛ ℭ | RUniq => uniq_borₛ ℭ end.
```

**`recv_view`** — the view of a receiver *(typing/dyn.v:81)*
```coq
Definition recv_view {ℭ 𝔐} (r: recv) (vw: ℭ →ₛ 𝔐) : ~~(recv_synty r ℭ) → recv_arg r 𝔐 :=
  match r return ~~(recv_synty r ℭ) → recv_arg r 𝔐 with
  | RShr => λ x, vw ~~$ₛ x.2
  | RUniq => λ b, (vw ~~$ₛ uniq_bor_current b, λ π, vw $ₛ uniq_bor_future b π)
  end.
```

**`recv_ty`** — the type of the receiver of a method *(typing/dyn.v:125)*
```coq
Definition recv_ty (r: recv) (κ: lft) {ℭ} (ty: type ℭ) : type (recv_synty r ℭ) :=
  match r return type (recv_synty r ℭ) with
  | RShr => &shr{κ} ty
  | RUniq => &uniq{κ} ty
  end.
```

**`method_sig`** — a method signature over the model `𝔐`: receiver, argument and result types (not mentioning `Self`), specification on the receiver's model *(typing/dyn.v:94)*
```coq
Record method_sig 𝔐 := MSig {
  ms_recv: recv;
  ms_args: syn_typel;
  ms_ret: syn_type;
  ms_ityl: lft → typel ms_args;
  ms_oty: lft → type ms_ret;
  ms_spec: pred' (~~ms_ret) → (Mask → proph_asn → Prop) → recv_arg ms_recv 𝔐 →
    plist indep_interp_of_syn_type ms_args → Mask → proph_asn → Prop;
}.
```

**`trait_spec`** — a trait: its methods, indexed by position *(typing/dyn.v:112)*
```coq
Record trait_spec 𝔐 := TraitSpec { tr_methods: list (method_sig 𝔐) }.
```

**`tr_uniq`** — the trait has a method with an `&mut self` receiver *(typing/dyn.v:117)*
```coq
Definition tr_uniq {𝔐} (Tr: trait_spec 𝔐) : Prop :=
  Exists (λ ms, ms.(ms_recv) = RUniq) Tr.(tr_methods).
```

**`view_proph_inj`** — a prophecy-injective view: the prophetic value of a concrete value is determined by its view (needed by the impls of a trait with an `&mut self` method) *(typing/dyn.v:71)*
```coq
Definition view_proph_inj {ℭ 𝔐} (vw: ℭ →ₛ 𝔐) : Prop :=
  ∀ xc: ~~ℭ, ∃ gp: 𝔐 → ℭ, ∀ π, gp (vw $ₛ vπ xc π) = vπ xc π.
```

**`view_proph_inj_noproph`** — every view of a type whose values carry no prophecy variable is prophecy-injective *(typing/dyn.v:74)*
```coq
Lemma view_proph_inj_noproph {ℭ 𝔐} (vw: ℭ →ₛ 𝔐) :
  (∀ xc: ~~ℭ, ξl xc = []) →
  view_proph_inj vw.
```

**`impl_fn`** — the function type of a method at the impl `ty`, `vw` *(typing/dyn.v:133)*
```coq
Definition impl_fn {𝔐} (ms: method_sig 𝔐) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐)
    : type (exec_funₛ unitₛ) :=
  fn (A:=lft) false
    (λ κ, FP (λ ϝ, [ϝ ⊑ₑ κ]) (recv_ty ms.(ms_recv) κ ty +:: ms.(ms_ityl) κ) (ms.(ms_oty) κ)
      AtomicClosed)
    (λ _ post pu '(r -:: al), ms.(ms_spec) post pu (recv_view ms.(ms_recv) vw r) al).
```

**`impl_fn_ptrs`** — the function pointers of the methods of an impl *(typing/dyn.v:268)*
```coq
Fixpoint impl_fn_ptrs {𝔐} (msl: list (method_sig 𝔐)) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐)
    : typel (replicate (length msl) (at_thin_ptrₛ (exec_funₛ unitₛ))) :=
  match msl with
  | [] => +[]
  | ms :: msl' => fn_ptr_ty (impl_fn ms ty vw) +:: impl_fn_ptrs msl' ty vw
  end.
```

**`vtable_ptr_ty`** — a vtable pointer of an impl (`Copy`), owning `vtable_impl` *(typing/dyn.v:237)*
```coq
Program Definition vtable_ptr_ty {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐)
    : type vtable_ptrₛ := …
```

**`markers`** — the marker traits of a trait object (`Send`, `Sync`) *(typing/dyn.v:281)*
```coq
Record markers := Markers { mk_send: bool; mk_sync: bool }.
```

**`vtable_impl`** — the vtable of an impl `ty`, `vw` at `vt`: its size and alignment, the functions of the methods (`impl_fn`), the pin of the impl (persistent) *(typing/dyn.v:210)*
```coq
Definition vtable_impl {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) (vtable: thin_ptr)
    (tid: thread_id) : iProp Σ := …
```

**`dyn_impl`** — the impl of a trait object: the vtable, the lifetime bound and the implied bounds of the concrete type, the markers, a prophecy-injective view for an `&mut self` method *(typing/dyn.v:295)*
```coq
Definition dyn_impl {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) {ℭ} (ty: type ℭ)
    (vw: ℭ →ₛ 𝔐) (vtable: thin_ptr) (tid: thread_id) : iProp Σ :=
  vtable_impl Tr ty vw vtable tid ∗ α ⊑ ty_lft ty ∗ elctx_interp ty.(ty_E) ∗
  ⌜mk_send mk → Send ty⌝ ∗ ⌜mk_sync mk → Sync ty⌝ ∗ ⌜tr_uniq Tr → view_proph_inj vw⌝.
```

**`dyn_ty`** — `dyn Tr + 'α` with the markers `mk` *(typing/dyn.v:317)*
```coq
Program Definition dyn_ty {𝔐} (Tr: trait_spec 𝔐) (α: lft) (mk: markers) : type (dynₛ 𝔐) := …
```

**`dyn_mty`** — the concrete MiniRust type in the metadata of a trait object *(typing/dyn.v:42)*
```coq
Definition dyn_mty x : mty := x.1.1.1.2.
```

**`dyn_model`** — the model of a trait object *(typing/dyn.v:45)*
```coq
Definition dyn_model x : ~~𝔐 := x.2.
```

**`dyn_of`** — the value of the trait object of an impl at the vtable `vtable` and a concrete value *(typing/dyn_rules.v:41)*
```coq
Definition dyn_of {𝔐 ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐) (vtable: thin_ptr) (dd: nat * nat) (xc: ~~ℭ)
    : ~~(dynₛ 𝔐) :=
  ((vtable, ty_mty ty), default (FVTuple []) (ty.(ty_fval) xc), dd, vw ~~$ₛ xc).
```

**`type_vtable_alloc_instr`** — `VtableAlloc`: a new vtable of an impl from the function pointers of its methods; it pins the impl *(typing/dyn_rules.v:219)*
```coq
Lemma type_vtable_alloc_instr {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) (vw: ℭ →ₛ 𝔐)
    (ql: list expr) (pl: plistc path _) E L I :
  IntoPlistc ql pl →
  typed_instr E L I
    (hzip_with (λ _ ty q, q ◁ᵥ ty) (impl_fn_ptrs Tr.(tr_methods) ty vw) pl)
    (VtableAlloc (ty_bsize ty) (ty_align ty) (MkTuple ql))
    (λ v, +[v ◁ᵥ vtable_ptr_ty Tr ty vw])
    (λ post _, λ mask π, ∀ l, post -[(l, ())] mask π).
```

**`type_unsize_dyn_own_instr`** — `Box<T> → Box<dyn Tr + 'α>` (`ConstructWideOp`, MiniRust's `ConstructWidePointer`) *(typing/unsize_dyn.v:360)*
```coq
Lemma type_unsize_dyn_own_instr {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} `{!Sized ℭ} (ty: type ℭ)
    (vw: ℭ →ₛ 𝔐) n p q E L I :
  n = ty_bsize ty →
  lctx_lft_incl E L α (ty_lft ty) →
  elctx_sat E L ty.(ty_E) →
  (mk_send mk → Send ty) →
  (mk_sync mk → Sync ty) →
  (tr_uniq Tr → view_proph_inj vw) →
  typed_instr E L I
    +[p ◁ᵥ own_ty n ty; q ◁ᵥ vtable_ptr_ty Tr ty vw]
    (BinOp (ConstructWideOp (syn_ptr_type (boxₛ (dynₛ 𝔐)))) p q)
    (λ v, +[v ◁ᵥ own_ty 0 (dyn_ty Tr α mk)])
    (λ post '-[a; v], λ mask π, ∀ dd, post -[(a.1, dyn_of ty vw v.1 dd a.2)] mask π).
```

**`type_unsize_dyn_shr_instr`** — `&'κ T → &'κ (dyn Tr + 'α)` (at a live `κ`) *(typing/unsize_dyn.v:376)*
```coq
Lemma type_unsize_dyn_shr_instr {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} `{!Sized ℭ} (ty: type ℭ)
    (vw: ℭ →ₛ 𝔐) κ p q E L I :
  lctx_lft_alive E L κ →
  lctx_lft_incl E L α (ty_lft ty) →
  elctx_sat E L ty.(ty_E) →
  (mk_send mk → Send ty) →
  (mk_sync mk → Sync ty) →
  (tr_uniq Tr → view_proph_inj vw) →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} ty; q ◁ᵥ vtable_ptr_ty Tr ty vw]
    (BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ (dynₛ 𝔐)))) p q)
    (λ v, +[v ◁ᵥ &shr{κ} (dyn_ty Tr α mk)])
    (λ post '-[a; v], post -[(a.1, dyn_of ty vw v.1 (0, 0) a.2)]).
```

**`type_size_of_val_dyn_instr`** — `size_of_val` of a trait object: the size in its vtable (`SizeOfOp LSDyn`) *(typing/dyn_rules.v:252)*
```coq
Lemma type_size_of_val_dyn_instr {𝔐} (Tr: trait_spec 𝔐) α mk κ p E L I :
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk)]
    (UnOp (SizeOfOp LSDyn) (UnOp MetaOp p))
    (λ v, +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk); v ◁ᵥ int_ty usize])
    (λ post '-[a], post -[a; Z.of_nat (mty_size (dyn_mty a.2))]).
```

**`type_align_of_val_dyn_instr`** — `align_of_val` of a trait object: the alignment in its vtable (`AlignOfOp LSDyn`) *(typing/dyn_rules.v:283)*
```coq
Lemma type_align_of_val_dyn_instr {𝔐} (Tr: trait_spec 𝔐) α mk κ p E L I :
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk)]
    (UnOp (AlignOfOp LSDyn) (UnOp MetaOp p))
    (λ v, +[p ◁ᵥ &shr{κ} (dyn_ty Tr α mk); v ◁ᵥ int_ty usize])
    (λ post '-[a], λ mask π, int_in_range usize (Z.of_nat (mty_align (dyn_mty a.2))) ∧
      post -[a; Z.of_nat (mty_align (dyn_mty a.2))] mask π).
```

**`type_delete_own_dyn_instr`** — free a `Box<dyn Tr>` with the size and the alignment of its vtable *(typing/dyn_rules.v:312)*
```coq
Lemma type_delete_own_dyn_instr {𝔐} (Tr: trait_spec 𝔐) α mk n p E L I :
  typed_instr E L I
    +[p ◁ᵥ own_ty n (dyn_ty Tr α mk)]
    (new_delete.delete [UnOp (SizeOfOp LSDyn) (UnOp MetaOp p);
      UnOp (AlignOfOp LSDyn) (UnOp MetaOp p); UnOp ThinPtrOp p])%E
    (λ _, +[])
    (λ post _, post -[]).
```

**`type_letcall_dyn_shr`** — a method call through `&dyn Tr` (`letcalldyn:`, MiniRust's `VTableMethodLookup`): the specification of the method at the model of the receiver *(typing/dyn_rules.v:361)*
```coq
Lemma type_letcall_dyn_shr {𝔐 ℭl 𝔇l 𝔈} (Tr: trait_spec 𝔐) α mk i 𝔄l 𝔅
    (ityl: lft → typel 𝔄l) (oty: lft → type 𝔅) spec κ p ql ql' Il ϝ'
    (T: tctx ℭl) (T': tctx 𝔇l) b e trx tr E L (C: cctx 𝔈)
    `{!IntoPlistc ql ql', !Closed (b :b: []) e} :
  Tr.(tr_methods) !! i = Some (MSig RShr 𝔄l 𝔅 ityl oty spec) →
  TCForall (Closed []) ql →
  Forall (lctx_lft_alive E L) L.*1.*1 →
  lctx_ictx_alive E L (InvCtx Il ϝ' AtomicClosed) →
  (∀ ϝ, elctx_sat (map (λ κ', ϝ ⊑ₑ κ') L.*1.*1 ++ E) L
    (fp_E (FP (λ ϝ, [ϝ ⊑ₑ κ]) (&shr{κ} (dyn_ty Tr α mk) +:: ityl κ)%T (oty κ) AtomicClosed) ϝ)) →
  tctx_extract_ctx E L (p ◁ᵥ &shr{κ} (dyn_ty Tr α mk) +::
    hzip_with (λ _ ty q, q ◁ᵥ ty) (ityl κ) ql') T T' trx →
  (∀ ret: val, typed_body E L (InvCtx Il ϝ' AtomicClosed) C (ret ◁ᵥ oty κ +:: T')
    (subst' b ret e) tr) -∗
  typed_body E L (InvCtx Il ϝ' AtomicClosed) C
    T
    (letcalldyn: b := p .{ i } ql in e)
    (trx ∘ (λ post '(r -:: adl) mask π, let '(al, dl) := psep adl in
      spec (λ v, tr post (v -:: dl)) (λ _ _, False%type) (dyn_model r.2) al mask π)).
```

**`type_letcall_dyn_uniq`** — a method call through `&mut dyn Tr`: the borrow of the trait object becomes one of the concrete value; the specification of the method at the current model and at the final model of the trait object *(typing/dyn_rules.v:466)*
```coq
Lemma type_letcall_dyn_uniq {𝔐 ℭl 𝔇l 𝔈} (Tr: trait_spec 𝔐) α mk i 𝔄l 𝔅
    (ityl: lft → typel 𝔄l) (oty: lft → type 𝔅) spec κ p ql ql' Il ϝ'
    (T: tctx ℭl) (T': tctx 𝔇l) b e trx tr E L (C: cctx 𝔈)
    `{!IntoPlistc ql ql', !Closed (b :b: []) e} :
  Tr.(tr_methods) !! i = Some (MSig RUniq 𝔄l 𝔅 ityl oty spec) →
  TCForall (Closed []) ql →
  Forall (lctx_lft_alive E L) L.*1.*1 →
  lctx_ictx_alive E L (InvCtx Il ϝ' AtomicClosed) →
  lctx_lft_alive E L κ →
  (∀ ϝ, elctx_sat (map (λ κ', ϝ ⊑ₑ κ') L.*1.*1 ++ E) L
    (fp_E (FP (λ ϝ, [ϝ ⊑ₑ κ]) (&uniq{κ} (dyn_ty Tr α mk) +:: ityl κ)%T (oty κ) AtomicClosed) ϝ)) →
  tctx_extract_ctx E L (p ◁ᵥ &uniq{κ} (dyn_ty Tr α mk) +::
    hzip_with (λ _ ty q, q ◁ᵥ ty) (ityl κ) ql') T T' trx →
  (∀ ret: val, typed_body E L (InvCtx Il ϝ' AtomicClosed) C (ret ◁ᵥ oty κ +:: T')
    (subst' b ret e) tr) -∗
  typed_body E L (InvCtx Il ϝ' AtomicClosed) C
    T
    (letcalldyn: b := p .{ i } ql in e)
    (trx ∘ (λ post '(r -:: adl) mask π, let '(al, dl) := psep adl in
      ∀ fut: proph_asn → 𝔐, fut π = (uniq_bor_future r π).2 →
      spec (λ v, tr post (v -:: dl)) (λ _ _, False)
        (dyn_model (uniq_bor_current r), fut) al mask π)%type).
```

**`dyn_subtype`** — `dyn Tr + 'α ≤ dyn Tr + 'β` for `β ⊑ α`, dropping markers *(typing/dyn.v:471)*
```coq
Lemma dyn_subtype {𝔐} (Tr: trait_spec 𝔐) α β mk mk' E L :
  lctx_lft_incl E L β α →
  (mk_send mk' → mk_send mk) →
  (mk_sync mk' → mk_sync mk) →
  subtype E L (dyn_ty Tr α mk) (dyn_ty Tr β mk') idₛ.
```

**`dyn_resolve`** — resolving a trait object (nothing to resolve) *(typing/dyn.v:462)*
```coq
Lemma dyn_resolve {𝔐} (Tr: trait_spec 𝔐) α mk E L :
  resolve E L (dyn_ty Tr α mk) (const (const True)).
```

**`UnsizeDyn`** — `UnsizeDyn Tr α mk tyc vw ty ty' f`: a value `x` of the sized `ty` is laid out as the value `f vtable dd x` of `ty'`, whose pointers have the metadata of the trait object of the impl `tyc`, `vw` at the vtable `vtable` (`PMVtable vtable (ty_mty tyc)`); its fancy value is that of `x` tagged with the metadata *(typing/unsize_dyn.v:34)*
```coq
Class UnsizeDyn `{!typeG Σ} {𝔐 ℭ 𝔄 𝔄'} (Tr: trait_spec 𝔐) (α: lft) (mk: markers)
    (tyc: type ℭ) (vw: ℭ →ₛ 𝔐) (ty: type 𝔄) (ty': type 𝔄')
    (f: thin_ptr → nat * nat → ~~𝔄 → ~~𝔄') : Prop := {
  unsize_dyn_sized : syn_sized 𝔄;
  unsize_dyn_kind : syn_kind 𝔄' = MKVtable;
  unsize_dyn_freeze : syn_freeze 𝔄' = false;
  unsize_dyn_pmeta vtable dd x : syn_pmeta (f vtable dd x) = PMVtable vtable (ty_mty tyc);
  unsize_dyn_vmty vtable dd x : syn_vmty (f vtable dd x) = syn_mty 𝔄;
  unsize_dyn_fval vtable dd x fv :
    syn_fval x = Some fv → syn_fval (f vtable dd x) = Some (FVDyn vtable (ty_mty tyc) fv);
  unsize_dyn_own vtable x d g tid : is_Some (syn_fval x) →
    dyn_impl Tr α mk tyc vw vtable tid ∗ ty_gho_own ty x d g tid ⊢
      ty_gho_own ty' (f vtable (d, g) x) (S (S d)) g tid;
  unsize_dyn_shr vtable dd κ x d g tid : is_Some (syn_fval x) →
    dyn_impl Tr α mk tyc vw vtable tid ∗ ty_shr ty κ x d g tid ⊢ ty_shr ty' κ (f vtable dd x) d g tid;
}.
```

**`unsize_dyn_base`** — `T` unsizes to `dyn Tr + 'α` (`dyn_of`) *(typing/unsize_dyn.v:159)*
```coq
Global Instance unsize_dyn_base {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} `{!Sized ℭ} (tyc: type ℭ) vw :
  UnsizeDyn Tr α mk tyc vw tyc (dyn_ty Tr α mk) (λ vtable dd xc, dyn_of tyc vw vtable dd xc).
```

**`unsize_dyn_tail`** — `S<T>` unsizes to `S<U>` if the last field `T` unsizes to `U` with a trait-object tail (`plast_map`) *(typing/unsize_dyn.v:180)*
```coq
Global Instance unsize_dyn_tail {𝔐} (Tr: trait_spec 𝔐) α mk {ℭ} (tyc: type ℭ) vw
    {𝔄l 𝔄 𝔄'} L (tyl: typel 𝔄l) (ty: type 𝔄) (ty': type 𝔄') f :
  UnsizeDyn Tr α mk tyc vw ty ty' f →
  UnsizeDyn Tr α mk tyc vw (tstruct_ty L (tyl h++ +[ty])) (tstruct_ty L (tyl h++ +[ty']))
    (λ vtable dd, plast_map (f vtable dd)).
```

**`type_unsize_dyn_gen_shr_instr`** — `&'κ T → &'κ U` along `UnsizeDyn` (e.g. `&S<T> → &S<dyn Tr>`, at a live `κ`) *(typing/unsize_dyn.v:233)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L458-L474)
```coq
Lemma type_unsize_dyn_gen_shr_instr {𝔐 ℭ 𝔄 𝔄'} (Tr: trait_spec 𝔐) α mk (tyc: type ℭ) vw
    (ty: type 𝔄) (ty': type 𝔄') f `{!UnsizeDyn Tr α mk tyc vw ty ty' f} κ p q E L I :
  lctx_lft_alive E L κ →
  lctx_lft_incl E L α (ty_lft tyc) →
  elctx_sat E L tyc.(ty_E) →
  (mk_send mk → Send tyc) →
  (mk_sync mk → Sync tyc) →
  (tr_uniq Tr → view_proph_inj vw) →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} ty; q ◁ᵥ vtable_ptr_ty Tr tyc vw]
    (BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ 𝔄'))) p q)
    (λ v, +[v ◁ᵥ &shr{κ} ty'])
    (λ post '-[a; v], post -[(a.1, f v.1 (0, 0)%nat a.2)]).
```

**`type_unsize_dyn_gen_own_instr`** — `Box<T> → Box<U>` along `UnsizeDyn` (e.g. `Box<S<T>> → Box<S<dyn Tr>>`) *(typing/unsize_dyn.v:294)* [(MiniRust link, operators.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/operators.md?plain=1#L458-L474)
```coq
Lemma type_unsize_dyn_gen_own_instr {𝔐 ℭ 𝔄 𝔄'} (Tr: trait_spec 𝔐) α mk (tyc: type ℭ) vw
    (ty: type 𝔄) (ty': type 𝔄') f `{!UnsizeDyn Tr α mk tyc vw ty ty' f} n p q E L I :
  n = ty_bsize ty →
  lctx_lft_incl E L α (ty_lft tyc) →
  elctx_sat E L tyc.(ty_E) →
  (mk_send mk → Send tyc) →
  (mk_sync mk → Sync tyc) →
  (tr_uniq Tr → view_proph_inj vw) →
  typed_instr E L I
    +[p ◁ᵥ own_ty n ty; q ◁ᵥ vtable_ptr_ty Tr tyc vw]
    (BinOp (ConstructWideOp (syn_ptr_type (boxₛ 𝔄'))) p q)
    (λ v, +[v ◁ᵥ own_ty 0 ty'])
    (λ post '-[a; v], λ mask π, ∀ dd, post -[(a.1, f v.1 dd a.2)] mask π).
```

**`type_size_of_val_shr_instr`** — `size_of_val` of the unsized referent of a shared reference (MiniRust's `ComputeSize` at its metadata: a slice, a trait object, a struct with an unsized tail) *(typing/unsize_dyn.v:436)* [(MiniRust link, machine.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/machine.md?plain=1#L383-L387) [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L255-L277)
```coq
Lemma type_size_of_val_shr_instr {𝔄} (ty: type 𝔄) κ p E L I :
  syn_kind 𝔄 ≠ MKThin →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} ty]
    (UnOp (SizeOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp p))
    (λ v, +[p ◁ᵥ &shr{κ} ty; v ◁ᵥ int_ty usize])
    (λ post '-[a], post -[a; Z.of_nat (ty_vsize ty a.2)]).
```

**`type_align_of_val_shr_instr`** — `align_of_val` of the unsized referent of a shared reference (MiniRust's `ComputeAlign` at its metadata) *(typing/unsize_dyn.v:446)* [(MiniRust link, machine.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/machine.md?plain=1#L389-L393) [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L255-L277)
```coq
Lemma type_align_of_val_shr_instr {𝔄} (ty: type 𝔄) κ p E L I :
  syn_kind 𝔄 ≠ MKThin →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} ty]
    (UnOp (AlignOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp p))
    (λ v, +[p ◁ᵥ &shr{κ} ty; v ◁ᵥ int_ty usize])
    (λ post '-[a], λ mask π, int_in_range usize (Z.of_nat (mty_align (ty_vmty ty a.2))) ∧
      post -[a; Z.of_nat (mty_align (ty_vmty ty a.2))] mask π).
```

### PCell and its permissions

**`cell_meta`** — the metadata of a cell: that of its contents, with every byte a cell (only the MiniRust types are kept) *(lang/minirust.v:4134)*
```coq
Fixpoint cell_meta (lm : layout_meta) : layout_meta :=
  match lm with
  | LMSized sm => LMSized (cell_sm sm.(sm_mty))
  | LMSlice em => LMSlice (cell_sm em.(sm_mty))
  | LMTail H hms tm => LMTail H (mty_erase <$> hms) (cell_meta tm)
  | LMInvalid k => LMInvalid k
  | LMDyn u => LMDyn u
  end.
```

**`lm_wfb`** — well-formed cell metadata (decided) *(lang/minirust.v:4211)*
```coq
Fixpoint lm_wfb (lm : layout_meta) : bool :=
  match lm with
  | LMSized sm | LMSlice sm => mty_wfb sm.(sm_mty) && bool_decide (sm = cell_sm sm.(sm_mty))
  | LMTail H hms tm =>
      bool_decide (sl_hwf H hms) && bool_decide (mty_erase <$> hms = hms) &&
      negb (lm_sized tm) && lm_wfb tm
  | LMInvalid _ | LMDyn _ => true
  end.
```

**`wf_lm`** — the index of the cell type: a well-formed cell metadata *(lang/minirust.v:4296)*
```coq
Definition wf_lm : Type := { lm : layout_meta | lm_wfb lm = true }.
```

**`syn_wlm`** — the index of the cell of contents of type `𝔄`: `cell_meta (syn_meta 𝔄)` *(prophecy/syn_type.v:1859)*
```coq
Definition syn_wlm 𝔄 : wf_lm :=
  mk_wf_lm (cell_meta (syn_meta 𝔄)) (Is_true_true_1 _ (lm_wf_cell_meta _ (syn_meta_wf 𝔄))).
```

**`pcell_pmeta`** — the metadata of a cell of id `g`: the length (a slice) or the metadata of a trait object encoded in `g` *(prophecy/syn_type.v:858)*
```coq
Definition pcell_pmeta (k : meta_kind) (g : positive) : ptr_meta :=
  match k with
  | MKLen => PMLen (pcell_slice_len g)
  | MKVtable => PMVtable (pcell_vtable g).1 (pcell_vtable g).2
  | MKThin => PMThin
  end.
```

**`pcell_vtable`** — the metadata of a trait object encoded in the id of a cell (chosen at creation, `gcell_create`) *(prophecy/syn_type.v:846)*
```coq
Definition pcell_vtable (g : positive) : thin_ptr * mty := (pcell_key g).2.
```

**`pcell_key`** — the key encoded in the id of a cell: a length and the metadata of a trait object *(prophecy/syn_type.v:842)*
```coq
Definition pcell_key (g : positive) : nat * (thin_ptr * mty) :=
  match decode (A:=positive * (nat * (thin_ptr * mty))) g with
  | Some (_, k) => k | None => (0%nat, ((1%positive, 0%Z), MBool)) end.
```

**`lm_cell_len`** — the length encoded in the id of a cell: the metadata of an unsized value, the number of fields of a sized one *(prophecy/syn_type.v:867)*
```coq
Definition lm_cell_len (lm : layout_meta) (pm : ptr_meta) : nat :=
  if pm is PMLen n then n else mty_nfields (lm_mty lm).
```

**`pcell_ty`** — `PCell<T>` for any `T` (`pcellₛ lm`): the id of the cell, registered at the value-dependent MiniRust type of its contents; a sized cell's id encodes its number of fields *(typing/pcell.v:82)*
```coq
Program Definition pcell_ty (lm: wf_lm) : type (pcellₛ lm) := …
```

**`cell_points_to_ty`** — the tracked permission to a cell, refined by its contents *(typing/pcell.v:442)*
```coq
Program Definition cell_points_to_ty {𝔄} (ty: type 𝔄) :
    type (trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄)) := …
```

**`type_pcell_new_instr`** — `PCell::new` for any `T: ?Sized`: a cell (of the metadata of the contents) and its permission from a box *(typing/pcell.v:556)*
```coq
Lemma type_pcell_new_instr {𝔄} n (ty: type 𝔄) p E L I :
  typed_instr E L I
    +[p ◁ᵥ own_ty n ty]
    (PCellNew [p])
    (λ v, +[p ◁ᵥ own_ty n (pcell_ty (syn_wlm 𝔄)); v ◁ᵥ cell_points_to_ty ty])
    (λ post '-[((l, bs), x)], λ mask π,
      ∀ (g: ~~(pcellₛ (syn_wlm 𝔄))) fb, syn_pmeta g = syn_pmeta x → syn_vfbytes_ok g fb →
        post -[((l, fb), g); (g, x)] mask π).
```

**`type_pcell_from_own_instr`** — turn a box of `ty` into a box of (cell, permission) in place *(typing/pcell.v:674)*
```coq
Lemma type_pcell_from_own_instr {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) p E L I :
  typed_instr E L I
    +[p ◁ᵥ own_ty n ty]
    (PCellFromOwn [p])
    (λ v, +[v ◁ᵥ own_ty n (pcell_pair_ty ty)])
    (λ post '-[((l, bs), x)], λ mask π, ∀ g fb,
      syn_vfbytes_ok (𝔄:=structₛ (pcell_pair_layout (syn_mty 𝔄))
        [pcellₛ (syn_wlm 𝔄); trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄)]) -[g; (g, x)] fb →
      post -[((l, fb), -[g; (g, x)])] mask π).
```

**`type_pcell_into_inner_instr`** — `PCell::into_inner` for any `T: ?Sized`: cell and permission back to the box of the contents *(typing/pcell.v:728)*
```coq
Lemma type_pcell_into_inner_instr {𝔄} n (ty: type 𝔄) p q E L I :
  typed_instr E L I
    +[p ◁ᵥ own_ty n (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ cell_points_to_ty ty]
    (PCellIntoInner [p; q])
    (λ v, +[v ◁ᵥ own_ty n ty])
    (λ post '-[((l, bs), g); (g', x)], λ mask π, g = g' ∧
      ∀ fb, syn_vfbytes_ok x fb → post -[((l, fb), x)] mask π).
```

**`type_pcell_load_sc_instr`** — read the cell through its permission *(typing/pcell.v:905)*
```coq
Lemma type_pcell_load_sc_instr {𝔄} κ (ty: type 𝔄) p q E L I :
  Copy ty →
  lctx_lft_alive E L κ →
  lctx_lft_alive E L (ty_lft ty) →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ &shr{κ} (cell_points_to_ty ty)]
    (Load ScOrd (ty_mty ty) p)
    (λ v, +[v ◁ᵥ ty])
    (λ post '-[(_, g); (_, (g', x))], λ mask π, g = g' ∧ post -[x] mask π).
```

**`type_pcell_store_sc_instr`** — write the cell through its unique permission *(typing/pcell.v:1003)*
```coq
Lemma type_pcell_store_sc_instr {𝔄} `{!NoCell 𝔄} κ (ty: type 𝔄) p q r E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ &uniq{κ} (cell_points_to_ty ty); r ◁ᵥ ty]
    (Store ScOrd (ty_mty ty) p r)
    (λ _, +[])
    (λ post '-[(_, g); bor; y], λ mask π,
      let '(_, (g', _), _, _, _, _) := bor in g = g' ∧
      (uniq_bor_future bor π = (g, vπ y π) → post -[] mask π)).
```

**`type_pcell_mcas_instr`** — compare-and-swap on the cell through its permission *(typing/pcell.v:1063)*
```coq
Lemma type_pcell_mcas_instr {𝔄} `{!NoCell 𝔄} κ (ty: type 𝔄) p q r1 r2 E L I :
  lctx_lft_alive E L κ →
  lctx_lft_alive E L (ty_lft ty) →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ &uniq{κ} (cell_points_to_ty ty); r1 ◁ᵥ ty; r2 ◁ᵥ ty]
    (MCAS (ty_mty ty) p r1 r2)
    (λ v, +[v ◁ᵥ bool_ty])
    (λ post '-[(_, g); bor; y1; y2], λ mask π,
      let '(_, (g', x), _, _, _, _) := bor in g = g' ∧
      if bool_decide (ty.(ty_val) x = ty.(ty_val) y1)
      then uniq_bor_future bor π = (g, vπ y2 π) → post -[true] mask π
      else uniq_bor_future bor π = (g, vπ x π) → post -[false] mask π).
```

**`type_pcell_borrow_instr`** — borrow a `&shr` view of the contents through a shared permission *(typing/pcell_borrow.v:29)*
```coq
Lemma type_pcell_borrow_instr {𝔄} κ (ty: type 𝔄) p q E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ &shr{κ} (cell_points_to_ty ty)]
    (PCellBorrow [p; q])
    (λ v, +[v ◁ᵥ &shr{κ} ty])
    (λ post '-[(l, g); (_, (g', x))], λ mask π, g = g' ∧ post -[(l, x)] mask π).
```

**`type_pcell_borrow_mut_instr`** — borrow a `&uniq` view of the contents through a unique permission *(typing/pcell_borrow.v:91)*
```coq
Lemma type_pcell_borrow_mut_instr {𝔄} κ (ty: type 𝔄) p q E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ &uniq{κ} (cell_points_to_ty ty)]
    (PCellBorrowMut [p; q])
    (λ v, +[v ◁ᵥ &uniq{κ} ty])
    (λ post '-[(l, g); bor], λ mask π,
      let '(_, (g', x), _, _, _, _) := bor in g = g' ∧
      ∀ bor', uniq_bor_current bor' = x →
        uniq_bor_future bor' π = (uniq_bor_future bor π).2 →
        (uniq_bor_future bor π).1 = g →
        uniq_bor_thin_ptr bor' = l →
        post -[bor'] mask π).
```

**`pcell_slice_len`** — the length encoded in the id of a cell (chosen at creation, `gcell_create`) *(prophecy/syn_type.v:845)*
```coq
Definition pcell_slice_len (g : positive) : nat := (pcell_key g).1.
```

**`type_unsize_pcell_own_instr`** — unsizing `Box<PCell<[T; n]>>` to `Box<PCell<[T]>>` (the same cell) *(typing/pcell_slice.v:118)*
```coq
Lemma type_unsize_pcell_own_instr {𝔄} `{!Sized 𝔄} k n `{!ArrayLen n} (ty: type 𝔄) p E L I :
  k = ty_bsize (array_ty n ty) →
  typed_instr E L I
    +[p ◁ᵥ own_ty k (pcell_ty (syn_wlm (arrayₛ n 𝔄)))]
    (BinOp (ConstructWideOp (syn_ptr_type (boxₛ (pcellₛ (syn_wlm (sliceₛ 𝔄)))))) p
      (MLit (VInt (Z.of_nat n))))
    (λ v, +[v ◁ᵥ own_ty 0 (pcell_ty (syn_wlm (sliceₛ 𝔄)))])
    (λ post '-[a], post -[a]).
```

**`type_unsize_pcell_shr_instr`** — unsizing `&PCell<[T; n]>` to `&PCell<[T]>` *(typing/pcell_slice.v:167)*
```coq
Lemma type_unsize_pcell_shr_instr {𝔄} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p E L I :
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm (arrayₛ n 𝔄)))]
    (BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ (pcellₛ (syn_wlm (sliceₛ 𝔄)))))) p
      (MLit (VInt (Z.of_nat n))))
    (λ v, +[v ◁ᵥ &shr{κ} (pcell_ty (syn_wlm (sliceₛ 𝔄)))])
    (λ post '-[a], post -[a]).
```

**`tctx_cell_points_to_unsize`** — unsizing the permission `PointsTo<[T; n]>` to `PointsTo<[T]>` *(typing/pcell_slice.v:259)*
```coq
Lemma tctx_cell_points_to_unsize {𝔄 𝔄l} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) p
    (T: tctx 𝔄l) E L :
  tctx_incl E L
    (p ◁ᵥ cell_points_to_ty (array_ty n ty) +:: T)
    (p ◁ᵥ cell_points_to_ty (slice_ty ty) +:: T)
    (λ post '((g, xs) -:: al), post ((g, array_to_list xs) -:: al)).
```

**`tctx_shr_cell_points_to_unsize`** — unsizing a shared permission `&PointsTo<[T; n]>` to `&PointsTo<[T]>` (a thin pointer: the same value) *(typing/pcell_slice.v:278)*
```coq
Lemma tctx_shr_cell_points_to_unsize {𝔄 𝔄l} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p
    (T: tctx 𝔄l) E L :
  tctx_incl E L
    (p ◁ᵥ &shr{κ} (cell_points_to_ty (array_ty n ty)) +:: T)
    (p ◁ᵥ &shr{κ} (cell_points_to_ty (slice_ty ty)) +:: T)
    (λ post '((l, (g, xs)) -:: al), post ((l, (g, array_to_list xs)) -:: al)).
```

### Raw pointers and points-to permissions

**`ptr_ty`** — a raw pointer (refined by its location) *(typing/pptr.v:30)*
```coq
Program Definition ptr_ty : type thin_ptrₛ := …
```

**`points_to_ty`** — the tracked points-to permission: a tracked box, value `((l, fbs), x)` *(typing/pptr.v:57)*
```coq
Definition points_to_ty {𝔄} (ty: type 𝔄) := tracked_ty (own_ty (ty_bsize ty) ty).
```

**`typed_pptr_to_own`** — pointer + permission → box *(typing/pptr.v:95)*
```coq
Lemma typed_pptr_to_own {𝔄} `{!Sized 𝔄} (perm ptr : path) (ty : type 𝔄) E L I :
  typed_instr E L I
    +[ptr ◁ᵥ ptr_ty; perm ◁ᵥ points_to_ty ty]
    (PPtr2Own [ptr; perm])
    (λ v, +[v ◁ᵥ own_ty (ty_bsize ty) ty])
    (λ post '-[l; ((l', bs), x)], λ mask π, l = l' ∧ post -[((l, bs), x)] mask π).
```

**`typed_pptr_from_own`** — box → pointer + permission *(typing/pptr.v:119)*
```coq
Lemma typed_pptr_from_own {𝔄} `{!Sized 𝔄} (p : path) (ty : type 𝔄) E L I :
  typed_instr E L I
    +[p ◁ᵥ own_ty (ty_bsize ty) ty]
    PPtrFromOwn
    (λ v, +[p ◁ᵥ ptr_ty; v ◁ᵥ points_to_ty ty])
    (λ post '-[((l, bs), x)], λ mask π, post -[l; ((l, bs), x)] mask π).
```

**`typed_pptr_borrow`** — borrow `&shr` contents from a shared points-to permission *(typing/pptr.v:138)*
```coq
Lemma typed_pptr_borrow {𝔄} `{!Sized 𝔄} κ (ptr perm_ref : path) (ty : type 𝔄) E L I :
  typed_instr E L I
    +[ptr ◁ᵥ ptr_ty; perm_ref ◁ᵥ &shr{κ} (points_to_ty ty)]
    (PPtrBorrow [ptr; perm_ref])
    (λ v, +[v ◁ᵥ &shr{κ} ty])
    (λ post '-[l; (cl, ((l', _), x))], λ mask π, l = l' ∧ post -[(l, x)] mask π).
```

**`typed_pptr_borrow_mut`** — borrow `&uniq` contents from a unique points-to permission; the permission's final value has the final bytes and value of the new borrow *(typing/pptr.v:172)*
```coq
Lemma typed_pptr_borrow_mut {𝔄} `{!Sized 𝔄} κ (ptr perm_ref : path) (ty : type 𝔄) E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[ptr ◁ᵥ ptr_ty; perm_ref ◁ᵥ &uniq{κ} (points_to_ty ty)]
    (PPtrMutBorrow [ptr; perm_ref])
    (λ v, +[v ◁ᵥ &uniq{κ} ty])
    (λ post '-[l; bor], λ mask π, let '(cl, ((l', _), x), ξi, d, g, idx) := bor in l = l' ∧
      ptr_valid_range l (syn_bsize 𝔄) ∧
      ∀ bor', uniq_bor_current bor' = x → uniq_bor_thin_ptr bor' = l →
      uniq_bor_future bor π = ((l, uniq_bor_fbytes bor' π), uniq_bor_future bor' π) →
      post -[bor'] mask π).
```

### Ghost and tracked values

**`ghost_ty`** — ghost (spec) values: no runtime content *(typing/ghost.v:65)*
```coq
Program Definition ghost_ty {𝔄} (ty: type 𝔄) : type (ghostₛ 𝔄) := …
```

**`tracked_ty`** — tracked (proof-only, linear) values *(typing/tracked.v:11)*
```coq
Program Definition tracked_ty {𝔄} (ty: type 𝔄) : type (trackedₛ 𝔄) := …
```

**`ghost_constant`** — introduce a ghost constant *(typing/ghost.v:104)*
```coq
Lemma ghost_constant {𝔄} E L I (ty : type 𝔄) (c: ~~𝔄) :
  typed_instr E L I
    +[]
    GhostOp
    (λ v, +[v ◁ᵥ ghost_ty ty])
    (λ post '-[], post -[c]).
```

**`ghost_snapshot`** — snapshot the model of a context element as a ghost value *(typing/ghost.v:113)*
```coq
Lemma ghost_snapshot {𝔄} E L I (t : tctx_elt 𝔄) (ty : type 𝔄) :
  typed_instr E L I
    +[t]
    GhostOp
    (λ v, +[t; v ◁ᵥ ghost_ty ty])
    (λ post '-[x], post -[x; x]).
```

**`ghost_compute`** — compute a ghost value from two context elements *(typing/ghost.v:122)*
```coq
Lemma ghost_compute {𝔄 𝔅 ℭ} E L I (t1 : tctx_elt 𝔄) (t2 : tctx_elt 𝔅) (ty: type ℭ)
    (f : (~~𝔄) → (~~𝔅) → (~~ℭ)) :
  typed_instr E L I
    +[t1; t2]
    GhostOp
    (λ v, +[t1; t2; v ◁ᵥ ghost_ty ty])
    (λ post '-[x; y], post -[x; y; f x y]).
```

Prophecy variables of ghost values (vstd's `ProphecyGhost<T>`, `design_docs/prophecy-ghost-design.md`): a tracked, zero-sized value of `proph_ghostₛ 𝔄` whose indep value is a witness of `~~𝔄` and the id of a prophecy variable of the syntactic type `ghostₛ 𝔄` (`proph_ghost_prvar`); its value (vstd's prophetic `value()`) is the value of the variable. It owns the token of the variable; a shared one guards the token by its lifetime, so that it can be a dependency of the resolution of another one.

**`proph_ghost_ty`** — `ProphecyGhost<T>`: owns the token of its variable, shared as a guard of the token *(typing/proph_ghost.v:39)*
```coq
Program Definition proph_ghost_ty {𝔄} : type (proph_ghostₛ 𝔄) := …
```

**`pg_var`** — the prophecy variable of a value *(typing/proph_ghost.v:26)*
```coq
Definition pg_var {𝔄} (x: ~~(proph_ghostₛ 𝔄)) : proph_var := proph_ghost_prvar x.1 x.2.
```

**`proph_ghost_value`** — vstd's `value()`: the value of the variable *(typing/proph_ghost.v:30)*
```coq
Lemma proph_ghost_value {𝔄} (x: ~~(proph_ghostₛ 𝔄)) π : vπ x π = π (pg_var x).
```

**`typed_proph_ghost_new`** — `ProphecyGhost::new()`: a fresh variable, at any value (`w`: a witness of the inhabitation of `~~𝔄`) *(typing/proph_ghost.v:141)*
```coq
Lemma typed_proph_ghost_new {𝔄} E L I (w: ~~𝔄) :
  typed_instr E L I
    +[]
    GhostOp
    (λ v, +[v ◁ᵥ @proph_ghost_ty 𝔄])
    (λ post '-[], λ mask π, ∀ x, post -[x] mask π).
```

**`typed_proph_ghost_resolve`** — `resolve(value)`: the variable is resolved to a ghost value *(typing/proph_ghost.v:154)*
```coq
Lemma typed_proph_ghost_resolve {𝔄} E L I p1 p2 (ty: type 𝔄) :
  typed_instr E L I
    +[p1 ◁ᵥ @proph_ghost_ty 𝔄; p2 ◁ᵥ ghost_ty ty]
    GhostOp
    (λ _, +[])
    (λ post '-[x; v], λ mask π, vπ x π = v → post -[] mask π).
```

**`typed_proph_ghost_resolve_dependent`** — `resolve_dependent(&u, f)`: resolved to `f` of the value of a shared one, at an alive lifetime *(typing/proph_ghost.v:171)*
```coq
Lemma typed_proph_ghost_resolve_dependent {𝔄 𝔅} E L I κ p1 p2 (f: ~~𝔅 → ~~𝔄) :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p1 ◁ᵥ @proph_ghost_ty 𝔄; p2 ◁ᵥ &shr{κ} (@proph_ghost_ty 𝔅)]
    GhostOp
    (λ _, +[p2 ◁ᵥ &shr{κ} (@proph_ghost_ty 𝔅)])
    (λ post '-[x; y], λ mask π, vπ x π = f (@vπ (proph_ghostₛ 𝔅) y.2 π) → post -[y] mask π).
```

**`typed_proph_ghost_resolve_dependent_2`** — `resolve_dependent_2(&u, &v, f)`: resolved to `f` of the values of two shared ones *(typing/proph_ghost.v:196)*
```coq
Lemma typed_proph_ghost_resolve_dependent_2 {𝔄 𝔅 ℭ} E L I κ1 κ2 p1 p2 p3
    (f: ~~𝔅 → ~~ℭ → ~~𝔄) :
  lctx_lft_alive E L κ1 →
  lctx_lft_alive E L κ2 →
  typed_instr E L I
    +[p1 ◁ᵥ @proph_ghost_ty 𝔄; p2 ◁ᵥ &shr{κ1} (@proph_ghost_ty 𝔅);
      p3 ◁ᵥ &shr{κ2} (@proph_ghost_ty ℭ)]
    GhostOp
    (λ _, +[p2 ◁ᵥ &shr{κ1} (@proph_ghost_ty 𝔅); p3 ◁ᵥ &shr{κ2} (@proph_ghost_ty ℭ)])
    (λ post '-[x; y; z], λ mask π,
      vπ x π = f (@vπ (proph_ghostₛ 𝔅) y.2 π) (@vπ (proph_ghostₛ ℭ) z.2 π) → post -[y; z] mask π).
```

**`typed_proph_ghost_resolve_dependent_3`** — `resolve_dependent_3(&u, &v, &w, f)`: resolved to `f` of the values of three shared ones *(typing/proph_ghost.v:233)*
```coq
Lemma typed_proph_ghost_resolve_dependent_3 {𝔄 𝔅 ℭ 𝔇} E L I κ1 κ2 κ3 p1 p2 p3 p4
    (f: ~~𝔅 → ~~ℭ → ~~𝔇 → ~~𝔄) :
  lctx_lft_alive E L κ1 →
  lctx_lft_alive E L κ2 →
  lctx_lft_alive E L κ3 →
  typed_instr E L I
    +[p1 ◁ᵥ @proph_ghost_ty 𝔄; p2 ◁ᵥ &shr{κ1} (@proph_ghost_ty 𝔅);
      p3 ◁ᵥ &shr{κ2} (@proph_ghost_ty ℭ); p4 ◁ᵥ &shr{κ3} (@proph_ghost_ty 𝔇)]
    GhostOp
    (λ _, +[p2 ◁ᵥ &shr{κ1} (@proph_ghost_ty 𝔅); p3 ◁ᵥ &shr{κ2} (@proph_ghost_ty ℭ);
            p4 ◁ᵥ &shr{κ3} (@proph_ghost_ty 𝔇)])
    (λ post '-[x; y; z; u], λ mask π,
      vπ x π = f (@vπ (proph_ghostₛ 𝔅) y.2 π) (@vπ (proph_ghostₛ ℭ) z.2 π)
        (@vπ (proph_ghostₛ 𝔇) u.2 π) → post -[y; z; u] mask π).
```

### Resource algebras

**`VerusRA`** — a Verus resource algebra: prophetic validity, a commutative monoid, validity closed under inclusion *(typing/ra.v:19)*
```coq
Record VerusRA (A : Type) := {
  vra_valid : A → proph_asn → Prop;
  vra_op : A → A → A;
  vra_unit : A;
  vra_closed_under_incl a b π : vra_valid (vra_op a b) π → vra_valid a π;
  vra_commutative a b : vra_op a b = vra_op b a;
  vra_associative a b c : vra_op a (vra_op b c) = vra_op (vra_op a b) c;
  vra_op_unit a : vra_op a vra_unit = a;
  vra_unit_valid π : vra_valid vra_unit π;
}.
```

**`vra_incl`** — inclusion: `a` is a part of `b` *(typing/ra.v:44)*
```coq
Definition vra_incl (a b : A) := ∃ c, vra_op P a c = b.
```

**`vra_conjunct_shared`** — `c` is included in every element that includes both `a` and `b` *(typing/ra.v:48)*
```coq
Definition vra_conjunct_shared (a b c : A) (π : proph_asn) :=
  ∀ p, vra_valid P p π → vra_incl a p → vra_incl b p → vra_incl c p.
```

**`vra_frame_preserving_update`** — deterministic frame-preserving update *(typing/ra.v:52)*
```coq
Definition vra_frame_preserving_update (a b : A) (π : proph_asn) :=
  ∀ c, vra_valid P (vra_op P a c) π → vra_valid P (vra_op P b c) π.
```

**`vra_frame_preserving_update_nondeterministic`** — frame-preserving update to one of a set of elements *(typing/ra.v:59)*
```coq
Definition vra_frame_preserving_update_nondeterministic
    (a : A) (bs : A → Prop) (f : A → A) (π : proph_asn) :=
  ∀ c, vra_valid P (vra_op P a c) π → bs (f c) ∧ vra_valid P (vra_op P (f c) c) π.
```

**`ra_ty`** — a tracked element of a Verus resource algebra *(typing/ra.v:196)*
```coq
Program Definition ra_ty  : type (ghostₛ (positiveₛ * 𝔄)) := …
```

**`typed_ra_alloc`** — allocate a resource *(typing/ra.v:458)*
```coq
Lemma typed_ra_alloc (p : path) (ty : type 𝔄) E L I :
  typed_instr E L I
    +[p ◁ᵥ ghost_ty ty]
    (RA_Alloc: p)
    (λ v, +[v ◁ᵥ raty])
    (λ post '-[x], λ mask π, vra_valid VRA x π ∧ ∀ γ, post -[(γ, x)] mask π).
```

**`typed_ra_join`** — combine two resources *(typing/ra.v:471)*
```coq
Lemma typed_ra_join (p1 p2 : path) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ raty; p2 ◁ᵥ raty]
    (RA_Join: p1 p2)
    (λ v, +[v ◁ᵥ raty])
    (λ post '-[(γ1, x1); (γ2, x2)], λ mask π, γ1 = γ2 ∧ post -[(γ1, vra_op VRA x1 x2)] mask π).
```

**`typed_ra_split`** — split a resource *(typing/ra.v:488)*
```coq
Lemma typed_ra_split (self p1 p2 : path) (ty : type 𝔄) E L I :
  typed_instr E L I
    +[self ◁ᵥ raty; p1 ◁ᵥ ghost_ty ty; p2 ◁ᵥ ghost_ty ty]
    (RA_Split: self p1 p2)
    (λ v, +[self ◁ᵥ raty; v ◁ᵥ raty])
    (λ post '-[(γ, x); x1; x2], λ mask π, x = vra_op VRA x1 x2 ∧ post -[(γ, x1); (γ, x2)] mask π).
```

**`typed_ra_update`** — frame-preserving update *(typing/ra.v:517)*
```coq
Lemma typed_ra_update (self p : path) (ty : type 𝔄) E L I :
  typed_instr E L I
    +[self ◁ᵥ raty; p ◁ᵥ ghost_ty ty]
    (RA_Update: self p)
    (λ v, +[v ◁ᵥ raty])
    (λ post '-[(γ, x); y], λ mask π, vra_frame_preserving_update VRA x y π ∧ post -[(γ, y)] mask π).
```

**`typed_ra_validate`** — a resource is valid *(typing/ra.v:575)*
```coq
Lemma typed_ra_validate κ (self : path) E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[self ◁ᵥ &shr{κ} raty]
    (RA_Validate: self)
    (λ _, +[])
    (λ post '-[(_, (γ, x))], λ mask π, (vra_valid VRA x π → post -[] mask π)).
```

**`typed_ra_weaken`** — drop part of a resource *(typing/ra.v:695)*
```coq
Lemma typed_ra_weaken κ (p1 p2 : path) (ty : type 𝔄) E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p1 ◁ᵥ &shr{κ} raty; p2 ◁ᵥ ghost_ty ty]
    (GhostRet [p1])
    (λ v, +[v ◁ᵥ &shr{κ} raty])
    (λ post '-[(l, (γ, x)); y], λ mask π, vra_incl VRA y x ∧ post -[(l, (γ, y))] mask π).
```

### Storage protocols

**`VerusSP`** — a Verus storage protocol: a commutative monoid with a prophetic relation to the stored map *(typing/proph_protocol.v:36)*
```coq
Class VerusSP (K V P : Type) `{Countable K} := {
  vsp_op : P → P → P;
  vsp_rel : P → gmap K V → proph_asn → Prop;
  vsp_unit : P;
  vsp_commutative a b : vsp_op a b = vsp_op b a;
  vsp_associative a b c : vsp_op a (vsp_op b c) = vsp_op (vsp_op a b) c;
  vsp_op_unit a : vsp_op a vsp_unit = a;
}.
```

**`vsp_incl`** — inclusion of protocol elements *(typing/proph_protocol.v:58)*
```coq
Definition vsp_incl p1 p2 := ∃ q, vsp_op p1 q = p2.
```

**`vsp_guards`** — the protocol element guarantees the store contains `b` *(typing/proph_protocol.v:61)*
```coq
Definition vsp_guards p b π := ∀ q t, vsp_rel (vsp_op p q) t π → b ⊆ t.
```

**`vsp_exchanges`** — exchange: protocol elements and deposits/withdrawals *(typing/proph_protocol.v:63)*
```coq
Definition vsp_exchanges p1 b1 p2 b2 π :=
  ∀ q t1, vsp_rel (vsp_op p1 q) t1 π → ∃ t2, vsp_rel (vsp_op p2 q) t2 π
    ∧ t1 ##ₘ b1 ∧ t2 ##ₘ b2 ∧ t1 ∪ b1 = t2 ∪ b2.
```

**`vsp_exchanges_nondeterministic`** — exchange to one of a set of outcomes *(typing/proph_protocol.v:72)*
```coq
Definition vsp_exchanges_nondeterministic p1 b1 (output_ok : P → gmap K V → Prop)
    (fsel : P → gmap K V → P * gmap K V * gmap K V) π :=
  ∀ q t1, vsp_rel (vsp_op p1 q) t1 π →
    output_ok (fsel q t1).1.1 (fsel q t1).1.2
    ∧ vsp_rel (vsp_op (fsel q t1).1.1 q) (fsel q t1).2 π
    ∧ t1 ##ₘ b1 ∧ (fsel q t1).2 ##ₘ (fsel q t1).1.2
    ∧ t1 ∪ b1 = (fsel q t1).2 ∪ (fsel q t1).1.2.
```

**`vsp_deposits`** — deposit stored values *(typing/proph_protocol.v:80)*
```coq
Definition vsp_deposits p1 b1 p2 π :=
  ∀ q t1, vsp_rel (vsp_op p1 q) t1 π → ∃ t2, vsp_rel (vsp_op p2 q) t2 π
    ∧ t1 ##ₘ b1 ∧ t1 ∪ b1 = t2.
```

**`vsp_withdraws`** — withdraw stored values *(typing/proph_protocol.v:84)*
```coq
Definition vsp_withdraws p1 p2 b2 π :=
  ∀ q t1, vsp_rel (vsp_op p1 q) t1 π → ∃ t2, vsp_rel (vsp_op p2 q) t2 π
    ∧ t2 ##ₘ b2 ∧ t1 = t2 ∪ b2.
```

**`vsp_updates`** — update the protocol element without touching the store *(typing/proph_protocol.v:88)*
```coq
Definition vsp_updates p1 p2 π :=
  ∀ q t1, vsp_rel (vsp_op p1 q) t1 π → vsp_rel (vsp_op p2 q) t1 π.
```

**`vsp_vra`** — the protocol monoid as a `VerusRA` with trivial validity *(typing/proph_protocol.v:115)*
```coq
Definition vsp_vra : VerusRA P := {|
  vra_valid _ _ := True;
  vra_op := vsp_op;
  vra_unit := vsp_unit;
  vra_closed_under_incl _ _ _ _ := I;
  vra_commutative := vsp_commutative;
  vra_associative := vsp_associative;
  vra_op_unit := vsp_op_unit;
  vra_unit_valid _ := I;
|}.
```

**`storable_ty`** — a tracked value that can be stored in a protocol *(typing/protocol.v:24)*
```coq
Program Definition storable_ty {𝔄} (ty: type 𝔄) : ghost_type (storableₛ 𝔄) := …
```

**`storable_new`** — make a tracked value storable *(typing/protocol.v:172)*
```coq
Lemma storable_new {𝔄} E L I p (ty : type 𝔄) :
  lctx_lft_alive E L (ty_lft ty) →
  typed_instr E L I
    +[p ◁ᵥ tracked_ty ty]
    GhostOp
    (λ v, +[v ◁ᵥ storable_ty ty])
    (λ post '-[x], λ mask π, ∀ n α, post -[(x, n, α)] mask π).
```

**`storable_into_inner`** — back to the tracked value *(typing/protocol.v:207)*
```coq
Lemma storable_into_inner {𝔄} E L I p (ty : type 𝔄) :
  typed_instr E L I
    +[p ◁ᵥ storable_ty ty]
    GhostOp
    (λ v, +[v ◁ᵥ tracked_ty ty])
    (λ post '-[(x, n, α)], λ mask π, post -[x] mask π).
```

**`typed_sp_alloc`** — allocate a storage protocol instance *(typing/protocol.v:317)*
```coq
Lemma typed_sp_alloc (k : K) (p s : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p ◁ᵥ ghost_ty tyA; s ◁ᵥ tracked_ty tyC]
    (SP_Alloc: p s)
    (λ v, +[v ◁ᵥ srty])
    (λ post '-[a; c], λ mask π, vsp_rel a {[ k := c ]} π ∧ ∀ γ, post -[(γ, a)] mask π).
```

**`typed_sp_exchange`** — exchange (protocol step) *(typing/protocol.v:376)*
```coq
Lemma typed_sp_exchange (k : K) (p1 p2 p3 p4 : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ srty; p2 ◁ᵥ tracked_ty tyC; p3 ◁ᵥ ghost_ty tyA; p4 ◁ᵥ ghost_ty tyC]
    (SP_Exchange: p1 p2 p3 p4)
    (λ v, +[p1 ◁ᵥ srty; v ◁ᵥ tracked_ty tyC])
    (λ post '-[(γ, p); s; new_p; new_s], λ mask π,
      vsp_exchanges p {[ k := s ]} new_p {[ k := new_s ]} π ∧
      post -[(γ, new_p); new_s] mask π).
```

**`typed_sp_deposit`** — deposit a stored value *(typing/protocol.v:401)*
```coq
Lemma typed_sp_deposit (k : K) (p1 p2 p3 : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ srty; p2 ◁ᵥ tracked_ty tyC; p3 ◁ᵥ ghost_ty tyA]
    (SP_Deposit: p1 p2 p3)
    (λ v, +[v ◁ᵥ srty])
    (λ post '-[(γ, p); s; new_p], λ mask π,
      vsp_deposits p {[ k := s ]} new_p π ∧ post -[(γ, new_p)] mask π).
```

**`typed_sp_withdraw`** — withdraw a stored value *(typing/protocol.v:422)*
```coq
Lemma typed_sp_withdraw (k : K) (p1 p2 p3 : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ srty; p2 ◁ᵥ ghost_ty tyA; p3 ◁ᵥ ghost_ty tyC]
    (SP_Withdraw: p1 p2 p3)
    (λ v, +[p1 ◁ᵥ srty; v ◁ᵥ tracked_ty tyC])
    (λ post '-[(γ, p); new_p; new_s], λ mask π,
      vsp_withdraws p new_p {[ k := new_s ]} π ∧ post -[(γ, new_p); new_s] mask π).
```

**`typed_sp_update`** — update the protocol state *(typing/protocol.v:443)*
```coq
Lemma typed_sp_update (p1 p2 : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ srty; p2 ◁ᵥ ghost_ty tyA]
    (SP_Update: p1 p2)
    (λ v, +[v ◁ᵥ srty])
    (λ post '-[(γ, p); new_p], λ mask π, vsp_updates p new_p π ∧ post -[(γ, new_p)] mask π).
```

**`typed_sp_guard`** — access a stored value under a guard *(typing/protocol.v:530)*
```coq
Lemma typed_sp_guard (k : K) (p1 p2 : path) E L I κ :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p1 ◁ᵥ &shr{κ} srty; p2 ◁ᵥ ghost_ty tyC]
    (SP_Guard: p1 p2)
    (λ v, +[v ◁ᵥ &shr{κ} (tracked_ty tyC)])
    (λ post '-[(l, (γ, p)); s], λ mask π, vsp_guards p {[ k := s ]} π ∧ post -[(l, s)] mask π).
```

**`typed_sp_borrow_mut`** — a unique borrow of a stored value, from a unique borrow of the element (withdraw into the borrow, deposit at its end) *(typing/protocol_borrow.v:114)*
```coq
Lemma typed_sp_borrow_mut (k : K) (upd : ~~ℭ → ~~𝔄) (updπ : ℭ → ~~𝔄) κ (p1 p2 p3 : path)
    (tyA : type 𝔄) E L I :
  (∀ v π, upd v = updπ (vπ v π)) →
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p1 ◁ᵥ &uniq{κ} srty; p2 ◁ᵥ ghost_ty tyA; p3 ◁ᵥ ghost_ty tyC]
    (SP_BorrowMut: p1 p2 p3)
    (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC)])
    (λ post '-[bor; lent; s], λ mask π, let '(_, (γ, p), _, _, _, _) := bor in
      vsp_withdraws p lent {[k := s]} π ∧ (∀ s', vsp_deposits lent {[k := s']} (upd s') π) ∧
      ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
        uniq_bor_future bor π = (γ, updπ (uniq_bor_future bor' π)) →
        uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor → post -[bor'] mask π).
```

**`typed_sp_borrow_mut_with_shr`** — the same, with a shared element as an extra guard of the withdrawal *(typing/protocol_borrow.v:161)*
```coq
Lemma typed_sp_borrow_mut_with_shr (k : K) (upd : ~~ℭ → ~~𝔄) (updπ : ℭ → ~~𝔄) κ
    (p1 p2 p3 p4 : path) (tyA : type 𝔄) E L I :
  (∀ v π, upd v = updπ (vπ v π)) →
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p1 ◁ᵥ &uniq{κ} srty; p2 ◁ᵥ &shr{κ} srty; p3 ◁ᵥ ghost_ty tyA; p4 ◁ᵥ ghost_ty tyC]
    (SP_BorrowMutWithShr: p1 p2 p3 p4)
    (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC)])
    (λ post '-[bor; (_, (γ', p')); lent; s], λ mask π,
      let '(_, (γ, p), _, _, _, _) := bor in γ = γ' ∧
      vsp_exchanges (vsp_op p p') ∅ (vsp_op lent p') {[k := s]} π ∧
      (∀ s', vsp_deposits lent {[k := s']} (upd s') π) ∧
      ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
        uniq_bor_future bor π = (γ, updπ (uniq_bor_future bor' π)) →
        uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor → post -[bor'] mask π).
```

**`vsp_pins`** — the protocol element keeps a key in the store *(typing/gsp_laws.v:29)*
```coq
Definition vsp_pins p k π := ∀ q t, vsp_rel (vsp_op p q) t π → k ∈ dom t.
```

**`vsp_lends`** — the lending law of guarded mutable borrows (LND-guard, LND-excl, LND-write) *(typing/gsp_laws.v:32)*
```coq
Definition vsp_lends (p_s p_m : P) (k : K) (v : V) (upd : V → P) π :=
  vsp_guards (vsp_op p_s p_m) {[k := v]} π ∧
  (∀ p' q t w, vsp_rel (vsp_op (vsp_op p' p_m) q) t π → ¬ vsp_guards p' {[k := w]} π) ∧
  (∀ q t v', vsp_rel (vsp_op (vsp_op p_s p_m) q) t π →
     vsp_rel (vsp_op (vsp_op p_s (upd v')) q) (<[k := v']> t) π).
```

**`gsp_ty`** — the protocol resource of a lend-capable (`gsp`) instance: owned, shared at an owned lifetime, or a claim of a lazy lend *(typing/gsp_uniq.v:251)*
```coq
Program Definition gsp_ty : type (ghostₛ (positiveₛ * 𝔄)) := …
```

**`gsp_sty`** — the settled protocol resource (no claim); its sharing registers the element as a share *(typing/gsp_typing.v:61)*
```coq
Program Definition gsp_sty : type (ghostₛ (positiveₛ * 𝔄)) := …
```

**`typed_gsp_alloc`** — allocate a lend-capable instance *(typing/gsp_typing.v:231)*
```coq
Lemma typed_gsp_alloc (k : K) (p s : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p ◁ᵥ ghost_ty tyA; s ◁ᵥ tracked_ty tyC]
    (GSP_Alloc: p s)
    (λ v, +[v ◁ᵥ gsty])
    (λ post '-[a; c], λ mask π, vsp_rel a {[ k := c ]} π ∧ ∀ γ, post -[(γ, a)] mask π).
```

**`typed_gsp_join`** — combine two elements *(typing/gsp_typing.v:250)*
```coq
Lemma typed_gsp_join (p1 p2 : path) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ gsty; p2 ◁ᵥ gsty]
    (GSP_Join: p1 p2)
    (λ v, +[v ◁ᵥ gsty])
    (λ post '-[(γ1, a1); (γ2, a2)], λ mask π, γ1 = γ2 ∧ post -[(γ1, vsp_op a1 a2)] mask π).
```

**`typed_gsp_split`** — split an element *(typing/gsp_typing.v:273)*
```coq
Lemma typed_gsp_split (self p1 p2 : path) (ty : type 𝔄) E L I :
  typed_instr E L I
    +[self ◁ᵥ gsty; p1 ◁ᵥ ghost_ty ty; p2 ◁ᵥ ghost_ty ty]
    (GSP_Split: self p1 p2)
    (λ v, +[self ◁ᵥ gsty; v ◁ᵥ gsty])
    (λ post '-[(γ, x); x1; x2], λ mask π, x = vsp_op x1 x2 ∧ post -[(γ, x1); (γ, x2)] mask π).
```

**`typed_gsp_exchange`** — exchange (protocol step) *(typing/gsp_typing.v:296)*
```coq
Lemma typed_gsp_exchange (k : K) (p1 p2 p3 p4 : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ gsty; p2 ◁ᵥ tracked_ty tyC; p3 ◁ᵥ ghost_ty tyA; p4 ◁ᵥ ghost_ty tyC]
    (GSP_Exchange: p1 p2 p3 p4)
    (λ v, +[p1 ◁ᵥ gsty; v ◁ᵥ tracked_ty tyC])
    (λ post '-[(γ, p); s; new_p; new_s], λ mask π,
      vsp_exchanges p {[ k := s ]} new_p {[ k := new_s ]} π ∧
      post -[(γ, new_p); new_s] mask π).
```

**`typed_gsp_deposit`** — deposit a stored value *(typing/gsp_typing.v:325)*
```coq
Lemma typed_gsp_deposit (k : K) (p1 p2 p3 : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ gsty; p2 ◁ᵥ tracked_ty tyC; p3 ◁ᵥ ghost_ty tyA]
    (GSP_Deposit: p1 p2 p3)
    (λ v, +[v ◁ᵥ gsty])
    (λ post '-[(γ, p); s; new_p], λ mask π,
      vsp_deposits p {[ k := s ]} new_p π ∧ post -[(γ, new_p)] mask π).
```

**`typed_gsp_withdraw`** — withdraw a stored value *(typing/gsp_typing.v:350)*
```coq
Lemma typed_gsp_withdraw (k : K) (p1 p2 p3 : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty tyA; p3 ◁ᵥ ghost_ty tyC]
    (GSP_Withdraw: p1 p2 p3)
    (λ v, +[p1 ◁ᵥ gsty; v ◁ᵥ tracked_ty tyC])
    (λ post '-[(γ, p); new_p; new_s], λ mask π,
      vsp_withdraws p new_p {[ k := new_s ]} π ∧ post -[(γ, new_p); new_s] mask π).
```

**`typed_gsp_update`** — update the protocol state *(typing/gsp_typing.v:375)*
```coq
Lemma typed_gsp_update (p1 p2 : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty tyA]
    (GSP_Update: p1 p2)
    (λ v, +[v ◁ᵥ gsty])
    (λ post '-[(γ, p); new_p], λ mask π, vsp_updates p new_p π ∧ post -[(γ, new_p)] mask π).
```

**`typed_gsp_exchange_nondeterministic`** — exchange a stored value for one of a set of outcomes *(typing/gsp_typing.v:398)*
```coq
Lemma typed_gsp_exchange_nondeterministic (k : K)
    (fsel : ~~𝔄 → gmap K (~~ℭ) → ~~𝔄 * gmap K (~~ℭ) * gmap K (~~ℭ))
    (p1 p2 p3 : path) (ty : type (funₛ (𝔄 * ℭ) Propₛ)) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ gsty; p2 ◁ᵥ tracked_ty tyC; p3 ◁ᵥ ghost_ty ty]
    (GSP_ExchangeNonDet: p1 p2 p3)
    (λ v, +[p1 ◁ᵥ gsty; v ◁ᵥ tracked_ty tyC])
    (λ post '-[(γ, p); s; new_pss], λ mask π,
      vsp_exchanges_nondeterministic p {[ k := s ]}
        (λ new_p new_b, ∃ new_s, new_b = {[ k := new_s ]} ∧ new_pss (new_p, new_s)) fsel π ∧
      ∀ new_p new_s, new_pss (new_p, new_s) → post -[(γ, new_p); new_s] mask π).
```

**`typed_gsp_withdraw_nondeterministic`** — withdraw a stored value chosen by the store *(typing/gsp_typing.v:435)*
```coq
Lemma typed_gsp_withdraw_nondeterministic (k : K)
    (fsel : ~~𝔄 → gmap K (~~ℭ) → ~~𝔄 * gmap K (~~ℭ) * gmap K (~~ℭ))
    (p1 p2 : path) (ty : type (funₛ (𝔄 * ℭ) Propₛ)) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty ty]
    (GSP_WithdrawNonDet: p1 p2)
    (λ v, +[p1 ◁ᵥ gsty; v ◁ᵥ tracked_ty tyC])
    (λ post '-[(γ, p); new_pss], λ mask π,
      vsp_exchanges_nondeterministic p ∅
        (λ new_p new_b, ∃ new_s, new_b = {[ k := new_s ]} ∧ new_pss (new_p, new_s)) fsel π ∧
      ∀ new_p new_s, new_pss (new_p, new_s) → post -[(γ, new_p); new_s] mask π).
```

**`typed_gsp_settle`** — take the claim of a finished lend (`gsp_ty` to `gsp_sty`) *(typing/gsp_typing.v:470)*
```coq
Lemma typed_gsp_settle (p : path) E L I :
  typed_instr E L I
    +[p ◁ᵥ gty]
    (GSP_Settle: p)
    (λ v, +[v ◁ᵥ gsty])
    (λ post '-[x], λ mask π, post -[x] mask π).
```

**`typed_gsp_unsettle`** — `gsp_sty` to `gsp_ty` *(typing/gsp_typing.v:484)*
```coq
Lemma typed_gsp_unsettle (p : path) E L I :
  typed_instr E L I
    +[p ◁ᵥ gsty]
    (GSP_Unsettle: p)
    (λ v, +[v ◁ᵥ gty])
    (λ post '-[x], λ mask π, post -[x] mask π).
```

**`typed_gsp_guard`** — access a stored value under a guard of a shared element *(typing/gsp_typing.v:497)*
```coq
Lemma typed_gsp_guard (k : K) (p1 p2 : path) E L I κ :
  typed_instr E L I
    +[p1 ◁ᵥ &shr{κ} gsty; p2 ◁ᵥ ghost_ty tyC]
    (GSP_Guard: p1 p2)
    (λ v, +[v ◁ᵥ &shr{κ} (tracked_ty tyC)])
    (λ post '-[(l, (γ, p)); s], λ mask π, vsp_guards p {[ k := s ]} π ∧ post -[(l, s)] mask π).
```

**`typed_gsp_weaken`** — weaken a shared element *(typing/gsp_typing.v:528)*
```coq
Lemma typed_gsp_weaken κ (p1 p2 : path) (tyA : type 𝔄) E L I :
  typed_instr E L I
    +[p1 ◁ᵥ &shr{κ} gsty; p2 ◁ᵥ ghost_ty tyA]
    (GSP_Weaken: p1 p2)
    (λ v, +[v ◁ᵥ &shr{κ} gsty])
    (λ post '-[(l1, (γ, x1)); x2], λ mask π, vsp_incl x2 x1 ∧ post -[(l1, (γ, x2))] mask π).
```

**`typed_gsp_borrow_mut_with_shr`** — a unique borrow of a stored value, from a shared element and a unique borrow of the lender's element (constant lender map) *(typing/gsp_typing.v:554)*
```coq
Lemma typed_gsp_borrow_mut_with_shr (k : K) κ (p0 p1 p2 p3 : path) (tyA : type 𝔄) E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p0 ◁ᵥ &shr{κ} gsty; p1 ◁ᵥ &uniq{κ} gty; p2 ◁ᵥ ghost_ty tyA; p3 ◁ᵥ ghost_ty tyC]
    (GSP_BorrowMutWithShr: p0 p1 p2 p3)
    (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC)])
    (λ post '-[(_, (γ', ps)); bor; pm'; s], λ mask π,
      let '(_, (γ, pm), _, _, _, _) := bor in γ = γ' ∧
      vsp_lends ps pm k s (λ _, pm') π ∧
      ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
        uniq_bor_future bor π = (γ, pm') →
        uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor → post -[bor'] mask π).
```

**`typed_gsp_borrow_mut`** — the same, without a shared element *(typing/gsp_typing.v:607)*
```coq
Lemma typed_gsp_borrow_mut (k : K) κ (p1 p2 p3 : path) (tyA : type 𝔄) E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p1 ◁ᵥ &uniq{κ} gty; p2 ◁ᵥ ghost_ty tyA; p3 ◁ᵥ ghost_ty tyC]
    (GSP_BorrowMut: p1 p2 p3)
    (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC)])
    (λ post '-[bor; pm'; s], λ mask π,
      let '(_, (γ, pm), _, _, _, _) := bor in
      vsp_lends vsp_unit pm k s (λ _, pm') π ∧
      ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
        uniq_bor_future bor π = (γ, pm') →
        uniq_bor_thin_ptr bor' = uniq_bor_thin_ptr bor → post -[bor'] mask π).
```

**`gsp_lent_ty`** — the claim object of a lend from an owned element (at the instance and the prophecy variable of the new borrow) *(typing/gsp_typing.v:673)*
```coq
Program Definition gsp_lent_ty (k : K) (upd : ~~ℭ → ~~𝔄) (κ : lft) :
    type (ghostₛ (positiveₛ * positiveₛ)) := …
```

**`gsp_lent_rel`** — the lender's element given back by a claim object: the map of the final value of the new borrow *(typing/gsp_typing.v:827)*
```coq
Definition gsp_lent_rel (upd : ~~ℭ → ~~𝔄) (π : proph_asn)
    (x : ~~ (ghostₛ (positiveₛ * positiveₛ))) (x' : ~~ (ghostₛ (positiveₛ * 𝔄))) : Prop :=
  x'.1 = x.1 ∧ ∃ v' : ~~ℭ, x'.2 = upd v' ∧
    @vπ (trackedₛ ℭ) v' π = (π (uniq_prvar (v' : ~~ (trackedₛ ℭ)) x.2)).1.
```

**`typed_gsp_lend_owned_with_shr`** — a unique borrow of a stored value, from a shared element and an owned lender's element (any lender map); the lender's element becomes a claim object *(typing/gsp_typing.v:725)*
```coq
Lemma typed_gsp_lend_owned_with_shr (k : K) (upd : ~~ℭ → ~~𝔄) κ (p0 p1 p2 : path) E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p0 ◁ᵥ &shr{κ} gsty; p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty tyC]
    (GSP_LendOwnedWithShr: p0 p1 p2)
    (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC); p1 ◁ᵥ gsp_lent_ty tyC k upd κ])
    (λ post '-[(l, (γ', ps)); (γ, pm); s], λ mask π,
      γ = γ' ∧ vsp_lends ps pm k s upd π ∧
      ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
        uniq_bor_thin_ptr bor' = l → post -[bor'; (γ, uniq_bor_ξi bor')] mask π).
```

**`typed_gsp_lend_owned`** — the same, without a shared element *(typing/gsp_typing.v:777)*
```coq
Lemma typed_gsp_lend_owned (k : K) (upd : ~~ℭ → ~~𝔄) κ (p1 p2 : path) E L I :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p1 ◁ᵥ gsty; p2 ◁ᵥ ghost_ty tyC]
    (GSP_LendOwned: p1 p2)
    (λ v, +[v ◁ᵥ &uniq{κ} (tracked_ty tyC); p1 ◁ᵥ gsp_lent_ty tyC k upd κ])
    (λ post '-[(γ, pm); s], λ mask π,
      vsp_lends vsp_unit pm k s upd π ∧
      ∀ bor' : ~~ (uniq_borₛ (trackedₛ ℭ)), uniq_bor_current bor' = s →
        post -[bor'; (γ, uniq_bor_ξi bor')] mask π).
```

**`unblock_tctx_gsp_lent`** — at the end of the lifetime of the lend, the claim object becomes the lender's element at the map of the final value of the borrow *(typing/gsp_typing.v:834)*
```coq
Lemma unblock_tctx_gsp_lent {𝔄l 𝔄l'} (k : K) (upd : ~~ℭ → ~~𝔄) κ (p : path)
    (T : tctx 𝔄l) (T' : tctx 𝔄l') E L f :
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ᵥ gsp_lent_ty tyC k upd κ +:: T)
    (p ◁ᵥ gsty +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), gsp_lent_rel upd π x x' ∧ f π xl xl').
```

**`typed_gsp_unit`** — the unit element of an instance, from a shared element *(typing/gsp_typing.v:857)*
```coq
Lemma typed_gsp_unit κ (p : path) E L I :
  typed_instr E L I
    +[p ◁ᵥ &shr{κ} gsty]
    (GSP_Unit: p)
    (λ v, +[p ◁ᵥ &shr{κ} gsty; v ◁ᵥ gsty])
    (λ post '-[(l, (γ, a))], λ mask π, post -[(l, (γ, a)); (γ, vsp_unit)] mask π).
```

### Invariants

**`local_inv_ty`** — a thread-local invariant (owns its contents; shared as RustBelt's `na_bor`) *(typing/local_inv.v:37)*
```coq
Program Definition local_inv_ty {𝔄 ℭ} (ty: type 𝔄) (pred: ~~𝔄 → ~~ℭ → Prop)
    : type (local_invₛ ℭ) := …
```

**`local_closer_ty`** — the closer of an open local invariant (holds the open tokens) *(typing/local_inv.v:99)*
```coq
Program Definition local_closer_ty {𝔄 ℭ} (κ: lft) (κl: list lkey) (ty: type 𝔄)
    (pred: ~~𝔄 → ~~ℭ → Prop) : type (local_invₛ ℭ) := …
```

**`typed_local_inv_alloc`** — allocate *(typing/local_inv.v:143)*
```coq
Lemma typed_local_inv_alloc {𝔄 ℭ} (p1 p2 : path) (ty : type 𝔄) (pred: ~~𝔄 → ~~ℭ → Prop)
    (tyCN : type (ℭ * namespaceₛ)) E L I :
  typed_inv_instr E L I
    +[p1 ◁ᵥ ghost_ty tyCN; p2 ◁ᵥ tracked_ty ty]
    GhostOp
    I
    (λ v, +[v ◁ᵥ local_inv_ty ty pred])
    (λ post '-[(c, N); v], λ mask π, pred v c ∧ post -[(N, c)] mask π).
```

**`typed_local_inv_open`** — open (gives the contents and a closer) *(typing/local_inv.v:195)*
```coq
Lemma typed_local_inv_open {𝔄 ℭ} (p : path) (ty : type 𝔄) (pred: ~~𝔄 → ~~ℭ → Prop) E L L' Il ϝ 𝛼 κ
    κl :
  lctx_lft_alive_count E L κ κl L' →
  typed_ctx_instr E L (InvCtx Il ϝ 𝛼)
    +[p ◁ᵥ &shr{κ} (local_inv_ty ty pred)]
    GhostOp
    L'
    (InvCtx (InvCtx_open κ :: Il) ϝ 𝛼)
    (λ v, +[v ◁ᵥ tracked_ty ty; v ◁ᵥ local_closer_ty κ κl ty pred])
    (λ post '-[(_, (N, c))], λ mask π, (↑N ⊆ mask) ∧
       ∀ v, pred v c → post -[v; (N, c)] (mask ∖ ↑N) π).
```

**`typed_local_inv_close`** — close with the closer (returns the open tokens) *(typing/local_inv.v:248)*
```coq
Lemma typed_local_inv_close {𝔄 ℭ} (p1 p2 : path) (ty : type 𝔄) (pred: ~~𝔄 → ~~ℭ → Prop) E L L' Il ϝ
    𝛼 κ κl :
  llctx_release L κl L' →
  typed_ctx_instr E L (InvCtx (InvCtx_open κ :: Il) ϝ 𝛼)
    +[p1 ◁ᵥ tracked_ty ty; p2 ◁ᵥ local_closer_ty κ κl ty pred]
    GhostOp
    L'
    (InvCtx Il ϝ 𝛼)
    (λ _, +[])
    (λ post '-[v; (N, c)], λ mask π, pred v c ∧ post -[] (mask ∪ ↑N) π).
```

**`typed_local_inv_destroy`** — deallocate, getting the contents back *(typing/local_inv.v:164)*
```coq
Lemma typed_local_inv_destroy {𝔄 ℭ} (p : path) (ty : type 𝔄) (pred: ~~𝔄 → ~~ℭ → Prop) E L I :
  typed_instr E L I
    +[p ◁ᵥ local_inv_ty ty pred]
    GhostOp
    (λ v, +[v ◁ᵥ tracked_ty ty])
    (λ post '-[(N, c)], λ mask π, ∀ v, pred v c → post -[v] mask π).
```

**`atomic_inv_ty`** — an atomic invariant *(typing/atomic_inv.v:35)*
```coq
Program Definition atomic_inv_ty {𝔄 ℭ} (ty: type 𝔄) (pred: ~~𝔄 → ~~ℭ → proph_asn → Prop) : type (invₛ ℭ) := …
```

**`atomic_closer_ty`** — the obligation to close an opened atomic invariant *(typing/atomic_inv.v:75)*
```coq
Program Definition atomic_closer_ty {𝔄 ℭ} (κ: lft) (ty: type 𝔄) (pred: ~~𝔄 → ~~ℭ → proph_asn → Prop) : type (invₛ ℭ) := …
```

**`typed_atomic_inv_alloc`** — allocate *(typing/atomic_inv.v:210)*
```coq
Lemma typed_atomic_inv_alloc {𝔄 ℭ} (p1 p2 : path) (ty : type 𝔄) (pred: ~~𝔄 → ~~ℭ → proph_asn → Prop)
    (tyCN : type (ℭ * namespaceₛ)) E L I :
  typed_inv_instr E L I
    +[p1 ◁ᵥ ghost_ty tyCN; p2 ◁ᵥ tracked_ty ty]
    GhostOp
    I
    (λ v, +[v ◁ᵥ atomic_inv_ty ty pred])
    (λ post '-[(c, N); v], λ mask π, pred v c π ∧ ∀ γ, post -[(N, γ, c)] mask π).
```

**`typed_atomic_inv_open`** — open (inside an atomic block) *(typing/atomic_inv.v:287)*
```coq
Lemma typed_atomic_inv_open {𝔄 ℭ} (p : path) (ty : type 𝔄) (pred: ~~𝔄 → ~~ℭ → proph_asn → Prop) E L
    Il ϝ n κ :
  lctx_lft_alive E L κ →
  typed_inv_instr E L (InvCtx Il ϝ (AtomicOpen n))
    +[p ◁ᵥ &shr{κ} (atomic_inv_ty ty pred)]
    GhostOp
    (InvCtx Il ϝ (AtomicOpen (n+1)))
    (λ v, +[v ◁ᵥ tracked_ty ty; v ◁ᵥ atomic_closer_ty κ ty pred])
    (λ post '-[(_, (N, γ, c))], λ mask π, (↑N ⊆ mask) ∧ ∀ v, pred v c π
      → post -[v; (N, γ, c)] (mask ∖ ↑N) π).
```

**`typed_atomic_inv_close`** — close *(typing/atomic_inv.v:350)*
```coq
Lemma typed_atomic_inv_close {𝔄 ℭ} (p1 p2 : path) (ty : type 𝔄) (pred: ~~𝔄 → ~~ℭ → proph_asn → Prop)
    E L Il ϝ n κ :
  typed_inv_instr E L (InvCtx Il ϝ (AtomicOpen (n+1)))
    +[p2 ◁ᵥ tracked_ty ty; p1 ◁ᵥ atomic_closer_ty κ ty pred]
    GhostOp
    (InvCtx Il ϝ (AtomicOpen n))
    (λ _, +[])
    (λ post '-[v; (N, γ, c)], λ mask π, pred v c π ∧ post -[] (mask ∪ ↑N) π).
```

**`typed_atomic_inv_destroy`** — deallocate *(typing/atomic_inv.v:241)*
```coq
Lemma typed_atomic_inv_destroy {𝔄 ℭ} (p : path) (ty : type 𝔄) (pred: ~~𝔄 → ~~ℭ → proph_asn → Prop) E
    L Il ϝ n :
  typed_inv_instr E L (InvCtx Il ϝ (AtomicOpen n))
    +[p ◁ᵥ atomic_inv_ty ty pred]
    GhostOp
    (InvCtx Il ϝ (AtomicOpen n))
    (λ v, +[v ◁ᵥ tracked_ty ty])
    (λ post '-[(N, γ, c)], λ mask π, ↑N ⊆ mask ∧ ∀ v, pred v c π → post -[v] mask π).
```

### Type constructors: modification and fixpoints

**`mod_ty`** — `<{f; fⁱ}> ty`: change the model along an isomorphism *(typing/mod_ty.v:11)*
```coq
Program Definition mod_ty {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) (fⁱ: 𝔅 →ₛ 𝔄) `{!Isoₛ f fⁱ} (ty: type 𝔄) : type 𝔅 := …
```

**`mod_ty_in`** — `ty <: <{f;fⁱ}> ty` *(typing/mod_ty.v:102)*
```coq
Lemma mod_ty_in {𝔄 𝔅} E L `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty :
  subtype E L ty (<{f;fⁱ}> ty) f.
```

**`mod_ty_out`** — `<{f;fⁱ}> ty <: ty` *(typing/mod_ty.v:112)*
```coq
Lemma mod_ty_out {𝔄 𝔅} E L f fⁱ `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty :
  subtype E L (<{f;fⁱ}> ty) ty fⁱ.
```

**`fix_ty`** — the fixpoint of a contractive type constructor *(typing/fixpoint.v:142)*
```coq
Program Definition fix_ty: type 𝔄 := …
```

**`fix_unfold_fold`** — `fix_ty T ≅ T (fix_ty T)` *(typing/fixpoint.v:228)*
```coq
Lemma fix_unfold_fold {𝔄} (T: type 𝔄 → type 𝔄) {HT: TypeContractive T} E L :
  eqtype E L (fix_ty T) (T (fix_ty T)) idₛ idₛ.
```

### Threads

**`join_handle`** — the handle of a spawned thread *(typing/spawn.v:27)*
```coq
Program Definition join_handle {𝔄 ℭ} (spec: (~~ℭ) → pred' (~~𝔄)) (ty: type 𝔄) : type (at_thin_ptrₛ (join_handleₛ ℭ))%ST := …
```

**`spawn_type`** — typing of `spawn` *(typing/spawn.v:108)*
```coq
Lemma spawn_type {𝔄 𝔅 ℭ} (c: ~~ℭ) (Φ: (~~ℭ) → pred' (~~𝔅)) call_once_val call_once_tr (fty: type 𝔄)
    (retty: type 𝔅)
    call_once `{!Send fty, !Send retty} :
  int_in_range isize (Z.of_nat (mty_align (syn_mty 𝔅) + mty_size (syn_mty 𝔅))) →
  typed_val call_once ((fn<()>(∅; fty) → retty) call_once_tr) (call_once_val, c) →
  let E ϝ := ty_outlives_E fty static ++ ty_outlives_E retty static in
  typed_val (spawn (syn_mty 𝔅) call_once) ((fn(E; fty) → join_handle Φ retty)
    (λ c,
      (λ post _ '-[a], λ Mask π, call_once_tr c (λ b Mask π, Φ c b Mask π) (λ _ _, False%type) -[a]
      ⊤ π ∧ ∀ li, post (li, c) Mask π)))
    (spawn (syn_mty 𝔅) call_once, c).
```

### Definitions used by the statements

Definitions that the statements above refer to, in full (the interface closure, `tools/interface/closure_check.py`).

**`IntoVecVal`** — a list of expressions that are the given values (for the argument lists of calls) *(typing/cont.v:6)*
```coq
Class IntoVecVal {n} (el: list expr) (vl: vec val n) :=
  into_vec_val: el = map of_val vl.
```

**`PCellBorrow`** — the program of `PCell::borrow`: the cell pointer itself *(typing/pcell_borrow.v:27)*
```coq
Definition PCellBorrow : val := (λ: ["pcell"; "perm"], "pcell")%V.
```

**`PCellBorrowMut`** — the program of `PCell::borrow_mut`: the cell pointer itself *(typing/pcell_borrow.v:88)*
```coq
Definition PCellBorrowMut : val := (λ: ["pcell"; "perm"], "pcell")%V.
```

**`PCellFromOwn`** — The form of `PCell::new` where the box holds the cell and the (zero-sized) permission, as a struct (`pcell_pair_ty`: the cell at offset `0`, the permission … *(typing/pcell.v:621)*
```coq
Definition PCellFromOwn : val := (λ: ["p"], "p")%V.
```

**`PCellIntoInner`** — `PCell::into_inner`, for any `T`: a box holding a cell and the permission of the cell give back a box holding the contents (the instance is destroyed, … *(typing/pcell.v:726)*
```coq
Definition PCellIntoInner : val := (λ: ["pcell"; "perm"], "pcell")%V.
```

**`PCellNew`** — `PCell::new`, for any `T` (`T: ?Sized`): the contents of a box become a cell (a new instance of the GMB library, registered, `gcell_create`, with an id that … *(typing/pcell.v:554)*
```coq
Definition PCellNew : val := (λ: ["p"], MkTuple [])%V.
```

**`PPtr2Own`** — the program of `PPtr::into_box`-like conversion: the pointer itself *(typing/pptr.v:93)*
```coq
Definition PPtr2Own : val := (λ: ["ptr"; "perm"], "ptr")%V.
```

**`PPtrBorrow`** — the program of `PPtr::borrow`: the pointer itself *(typing/pptr.v:136)*
```coq
Definition PPtrBorrow : val := (λ: ["ptr"; "perm_ref"], "ptr")%V.
```

**`PPtrMutBorrow`** — the program of `PPtr::borrow_mut`: the pointer itself *(typing/pptr.v:170)*
```coq
Definition PPtrMutBorrow : val := (λ: ["ptr"; "perm_ref"], "ptr")%V.
```

**`ResOwn`** — The types whose resolved ownership is their ownership (no unique borrow is reachable from their values) *(typing/type.v:2257)*
```coq
Class ResOwn `{!typeG Σ} {𝔄} (ty: type 𝔄) :=
  res_own x d g tid : ty.(ty_gho_res) x d g tid ⊣⊢ ty.(ty_gho_own) x d g tid.
```

**`GhostTrivial`** — The types whose ownership holds of every value at any depths (no ghost state or resources owned: integers, booleans, raw pointers, `()`, structs of those) *(typing/type.v:2263)*
```coq
Class GhostTrivial `{!typeG Σ} {𝔄} (ty: type 𝔄) : Prop :=
  ghost_trivial x d g tid : ⊢ ty.(ty_gho_own) x d g tid.
```

**`array_lay`** — Arrays (constant indices)  An array ``𝔄; n`` is the struct of `n` fields of type `𝔄` at the array layout (`array_layout` of `lang/minirust.v`: element `i` … *(typing/bytes_layout.v:918)*
```coq
Notation array_lay n 𝔄 := (array_layout n (syn_bsize 𝔄) (syn_align 𝔄)).
```

**`box_addr_expr`** — the address of a box value (its thin pointer) *(typing/drop_box.v:35)*
```coq
Notation box_addr_expr e := (UnOp ThinPtrOp e%E).
```

**`box_mapₛ`** — The map of the pointee of a box; the location and the bytes are kept *(prophecy/syn_type.v:2335)*
```coq
Program Definition box_mapₛ {𝔄 𝔄'} (f : 𝔄 →ₛ 𝔄') : (boxₛ 𝔄 →ₛ boxₛ 𝔄') := …
```

**`bx_fbs`** — the bytes of a box value *(prophecy/syn_type.v:714)*
```coq
Definition bx_fbs {A} (x: (thin_ptr * list fbyte) * A) : list fbyte := x.1.2.
```

**`bx_val`** — the pointee value of a box value *(prophecy/syn_type.v:715)*
```coq
Definition bx_val {A} (x: (thin_ptr * list fbyte) * A) : A := x.2.
```

**`cctx_elt`** — an element of a continuation context *(typing/cont_context.v:14)*
```coq
Record cctx_elt 𝔄 := CCtxe {
  cctxe_k: val;
  cctxe_L: llctx;
  cctxe_I: invctx;
  cctxe_Al: syn_typel; 
  cctxe_n: nat;
  cctxe_T: vec val cctxe_n → tctx cctxe_Al;
  cctxe_tr: predl_trans' cctxe_Al 𝔄;
}.
```

**`cells_shift`** — a cell region shifted by `o` bytes *(prophecy/syn_type.v:803)*
```coq
Definition cells_shift (o : nat) (r : cell_region) : cell_region :=
  (λ c, ((o + c.1)%nat, c.2)) <$> r.
```

**`elctx_elt`** — an element of an external lifetime context: an inclusion `κ ⊑ κ'` *(typing/lft_contexts.v:10)*
```coq
Definition elctx_elt : Type := lft * lft.
```

**`elctx_elt_interp`** — An element of the local lifetime context: the lifetime, its parents and its count of outstanding open tokens (see `lft_count.v`) *(typing/lft_contexts.v:32)*
```coq
Definition elctx_elt_interp `{!invGS Σ, !llft_logicGS Σ} (x : elctx_elt) : iProp Σ := …
```

**`enum_discr`** — the discriminant of an enum layout *(typing/bytes_layout.v:198)*
```coq
Definition enum_discr (EL: enum_layout) (𝔄l: syn_typel) : discr := (enum_ly EL 𝔄l).(el_discr).
```

**`enum_meta`** — the layout metadata of an enum *(prophecy/syn_type.v:956)*
```coq
Definition enum_meta (EL : enum_layout) (ms : list mty) (cs : list cell_region)
    (pbs : list pbytes) : layout_meta :=
  let EL' := enum_lay EL ms pbs in
  LMSized (SM (enum_mty EL ms pbs) (variant_cells (enum_mty EL ms pbs) cs)
    (PBEnum EL'.(el_discr) (zip EL'.(el_vars).*1 pbs) EL'.(el_size))).
```

**`enum_offset`** — The offset of the payload of variant `i` *(typing/bytes_layout.v:200)*
```coq
Definition enum_offset (EL: enum_layout) (𝔄l: syn_typel) (i: nat) : nat :=
  default 0%nat (fst <$> (enum_ly EL 𝔄l).(el_vars) !! i).
```

**`eval_path`** — the value of a path (`None` if it is not a closed value expression) *(typing/type_context.v:62)*
```coq
Fixpoint eval_path (p: path) : option val := match p with
  | BinOp OffsetOp e (#(VInt n))%E => match eval_path e with
      Some #(VPtr l) => Some #(l +ₗ n) | _ => None end
  | e => to_val e end.
```

**`fields_ty`** — the type of a list of fields (as a product) *(typing/struct.v:152)*
```coq
Fixpoint fields_ty {𝔄l} (tyl: typel 𝔄l) : type (Π! 𝔄l) :=
  match tyl in hlist _ 𝔄l return type (Π! 𝔄l) with
  | +[] => fields_nil_ty
  | ty +:: tyl' => fields_cons_ty ty (fields_ty tyl')
  end.
```

**`fun_own`** — A function value: the closure `v` of the value `x` of a function type (`exec_funₛ`, whose values carry their closure) *(typing/type_context.v:102)*
```coq
Definition fun_own {ℭ} (ty: type (exec_funₛ ℭ)) (x: ~~ (exec_funₛ ℭ)) (tid: thread_id)
    (v: val) : iProp Σ := …
```

**`gstruct_of`** — A type of fields as a struct of layout `L` *(typing/struct.v:309)*
```coq
Program Definition gstruct_of {𝔄l} (L: struct_layout) (u: bool) (tyl: typel 𝔄l)
    : type (gstructₛ L u 𝔄l) := …
```

**`invctx_atomic_state`** — the atomic state of an invariant context *(typing/inv_context.v:15)*
```coq
Inductive invctx_atomic_state : Type := …
```

**`lft_intersect_list`** — the intersection of a list of lifetimes *(typing/lifetime.v:8)*
```coq
Notation lft_intersect_list l := (foldr (⊓) static l).
```

**`llctx_elt`** — An element of the local lifetime context: the lifetime, its parents and its count of outstanding open tokens (see `lft_count.v`) *(typing/lft_contexts.v:24)*
```coq
Definition llctx_elt : Type := lkey * nat.
```

**`llft_empty`** — the static lifetime of the local lifetime logic *(lifetime/lifetime_full.v:91)*
```coq
Definition llft_empty : lft := ∅.
```

**`parray_set`** — the array of `n` elements from a list (the missing ones at a witness) *(typing/slice_ty.v:403)*
```coq
Fixpoint parray_set {A} {F: A → Type} {X} (n: nat) :
    plist F (replicate n X) → list (F X) → plist F (replicate n X) :=
  match n with
  | 0 => λ xs _, xs
  | S n' => λ xs ys, default (phd xs) (head ys) -:: parray_set n' (ptl xs) (tail ys)
  end.
```

**`pcell_pair_layout`** — The struct of a cell and its permission, for contents of MiniRust type `m` *(typing/pcell.v:610)*
```coq
Definition pcell_pair_layout (m: mty) : struct_layout :=
  SL [0; mty_size m]%nat (mty_size m) (mty_align m).
```

**`plain_meta`** — A type without cells whose possible bytes are those of its MiniRust type *(prophecy/syn_type.v:929)*
```coq
Definition plain_meta (m : mty) : layout_meta := LMSized (SM m [] (mty_pbytes m)).
```

**`plist_to_list`** — the list of a list of values of the same type *(prophecy/syn_type.v:574)*
```coq
Fixpoint plist_to_list {A: Type} {U: Type} {Xl} (xl: plist (λ (_ : A), U) Xl) : list U :=
  match Xl, xl with [], _ => [] | _::_, x -:: xl' => x :: (plist_to_list xl') end.
```

**`pm_len`** — The length of a raw pointer: its metadata (`0` for a thin pointer) *(typing/rptr.v:56)*
```coq
Definition pm_len (pm: ptr_meta) : nat := if pm is PMLen n then n else 0.
```

**`proph`** — prophetic values (functions of the prophecy assignment) *(prophecy/syn_type.v:494)*
```coq
Notation proph A := (proph_asn → A).
```

**`proph_var`** — a prophecy variable: its type and its identifier *(prophecy/syn_type.v:485)*
```coq
Record proph_var := PrVar { pv_ty: syn_typei; pv_id: positive }.
```

**`pset`** — Replacing the entry `i` of a `plist` *(typing/union.v:257)*
```coq
Fixpoint pset {A} {F: A → Type} {Xl: list A} : plist F Xl → ∀ i, F (Xl !!ₗ i) → plist F Xl :=
  match Xl return plist F Xl → ∀ i : fin (length Xl), F (Xl !!ₗ i) → plist F Xl with
  | [] => λ _, fin_0_inv _
  | X :: Xl' => λ xl, fin_S_inv (λ i, F ((X :: Xl') !!ₗ i) → plist F (X :: Xl'))
      (λ x, x -:: ptl xl) (λ j x, phd xl -:: @pset A F Xl' (ptl xl) j x)
  end.
```

**`ptr_value`** — the MiniRust pointer value of a location and a metadata *(prophecy/syn_type.v:906)*
```coq
Definition ptr_value (l : thin_ptr) (pm : ptr_meta) : Value :=
  match pm with
  | PMThin => VPtr l
  | PMLen n => VWPtr l (VMLen (Z.of_nat n))
  | PMVtable vtable _ => VWPtr l (VMVtable vtable)
  end.
```

**`resolve_keep`** — Resolution that keeps the resolved ownership `ty_gho_res` (see the place type `OfRes` of `typing/ltype.v`): as `resolve`, and in addition the resolved … *(typing/type.v:2247)*
```coq
Definition resolve_keep `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (ty: type 𝔄)
    (Φ: ~~ 𝔄 → proph_asn → Prop) : Prop :=
  ∀G F x d g tid, Timeless G → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗ (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
    ty.(ty_gho_own) x d g tid ={F}=∗ |={F}▷=>^(d*(g+1)) |={F}=>
      ⟨π, Φ x π⟩ ∗ G ∗ ty.(ty_gho_res) x d g tid.
```

**`struct_goffset`** — The offset of field `j` (`struct_offset` for `u = false`) *(typing/bytes_layout.v:808)*
```coq
Definition struct_goffset (L: struct_layout) (u: bool) (𝔄l: syn_typel) (pm: ptr_meta) (j: nat) : nat :=
  if u then default 0%nat (tstruct_goffsets L 𝔄l pm !! j) else struct_offset L 𝔄l j.
```

**`struct_meta`** — the layout metadata of a struct *(prophecy/syn_type.v:931)*
```coq
Definition struct_meta (L : struct_layout) (ms : list mty) (cs : list cell_region)
    (pbs : list pbytes) : layout_meta :=
  let L' := struct_lay L ms in
  LMSized (SM (struct_mty L ms) (tuple_cells (struct_mty L ms) cs)
    (PBTuple (zip L'.(sl_offsets) pbs) L'.(sl_size))).
```

**`subst_plv`** — the substitution of a list of values for a list of binders *(typing/function.v:30)*
```coq
Fixpoint subst_plv {𝔄l} (bl: plistc binder 𝔄l) (vl: plistc val 𝔄l) (e: expr) : expr :=
  match 𝔄l, bl, vl with
  | [], _, _ => e
  | _::_, b -:: bl', v -:: vl' => subst' b v (subst_plv bl' vl' e)
  end.
```

**`syn_cfbytes`** — The canonical fancy bytes of a value (`fv_fbytes` of its fancy value): the bytes that a typed store writes, with the canonical labels of its cells *(prophecy/syn_type.v:3694)*
```coq
Definition syn_cfbytes {𝔄} (x: ~~𝔄) : list fbyte :=
  match syn_fval x with
  | Some fv => fv_fbytes (syn_mty 𝔄) fv
  | None => replicate (syn_bsize 𝔄) (inr Uninit)
  end.
```

**`syn_nocell`** — The syntactic types whose values embed no cells (`pcellₛ`): those with no `pcellₛ` in a product or sum component *(prophecy/syn_type.v:1294)*
```coq
Fixpoint syn_nocell (𝔄: syn_type) : bool :=
  match 𝔄 with
  | pcellₛ _ | sliceₛ _ | dynₛ _ => false
  | uninit_lmₛ lm => lm_sized (`lm)
  | enumₛ _ 𝔄l | gstructₛ _ _ 𝔄l | unionₛ _ 𝔄l => forallb syn_nocell 𝔄l
  | _ => true
  end.
```

**`syn_venc`** — The canonical bytes of a value that has a MiniRust value: the plain bytes of its encoding (the bytes that a typed store writes) *(typing/bytes_layout.v:1538)*
```coq
Definition syn_venc {𝔄} (x: ~~𝔄) : option (list fbyte) :=
  (λ w, inr <$> encode_value (syn_mty 𝔄) w) <$> syn_val x.
```

**`syn_vfbytes_ok`** — The fancy bytes of a value at its value-dependent MiniRust type  `syn_vfbytes_ok x fbs`: `fbs` are fancy bytes of the value `x` at its value-dependent … *(typing/bytes_layout.v:1493)*
```coq
Definition syn_vfbytes_ok {𝔄} (x: ~~𝔄) (fbs: list fbyte) : Prop :=
  ∃ R, reg_wf R ∧ length fbs = syn_vbsize x ∧
    ∃ fv, syn_fval x = Some fv ∧ frepr R (syn_vmty x) fbs (fv_top fv).
```

**`tctx_elt_interp`** — Type Context Element Interpretation *(typing/type_context.v:94)*
```coq
Definition tctx_elt_interp {𝔄} (tid: thread_id) (t: tctx_elt 𝔄) (x: ~~ 𝔄)
  : iProp Σ := …
```

**`thread_id`** — a thread identifier (the name of its non-atomic invariant pool) *(typing/type.v:47)*
```coq
Definition thread_id := na_inv_pool_name.
```

**`ty_vsize`** — the size of a value of a type (that of its MiniRust type at the value) *(typing/type.v:961)*
```coq
Definition ty_vsize `{!typeG Σ} {𝔄} (ty: type 𝔄) (x: ~~𝔄) : nat := mty_size (ty_vmty ty x).
```

**`tyl_E`** — the external lifetime contexts of the types of a list *(typing/type.v:1347)*
```coq
Definition tyl_E `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) : elctx :=
  concat ((λ _, ty_E) +c<$> tyl).
```

**`tyl_outlives_E`** — the types of a list outlive `κ` *(typing/type.v:1349)*
```coq
Definition tyl_outlives_E `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) (κ: lft) : elctx :=
  concat ((λ _ ty, ty_outlives_E ty κ) +c<$> tyl).
```

**`typel_idx`** — The index of a list of types *(typing/struct.v:381)*
```coq
Definition typel_idx `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) : syn_typel := 𝔄l.
```

**`ulm_pmeta`** — the pointer metadata of an unsized layout metadata *(prophecy/syn_type.v:69)*
```coq
Definition ulm_pmeta (k: meta_kind) : ulm_car k → ptr_meta :=
  match k with
  | MKLen => λ n, PMLen n
  | MKVtable => λ x, PMVtable x.1 x.2
  | MKThin => λ _, PMThin
  end.
```

**`unil_ty`** — the union type with no fields *(typing/union.v:46)*
```coq
Program Definition unil_ty (UL: union_layout) : type (unionₛ UL []) := …
```

**`uninitₛ`** — Uninitialized memory of a layout metadata (`uninit_lmₛ lm`, `lm : wf_ulm`, see `uninit_meta` in `lang/minirust.v`); `uninitₛ n a` is `n` bytes aligned to `a` *(prophecy/syn_type.v:65)*
```coq
Notation uninitₛ n a := (uninit_lmₛ (ulm_sz n a)).
```

**`union_chs`** — the chunks of a union of a given layout and field types *(prophecy/syn_type.v:1317)*
```coq
Definition union_chs (UL: union_layout) (𝔄l: list syn_type) : list (nat * nat) :=
  (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks).
```

**`union_fchunks`** — The chunks of a union are part of its prophetic value (`design_docs/unions.md`, §5.5); `fchunks` is in `lang/fvalue.v` *(prophecy/syn_type.v:1322)*
```coq
Definition union_fchunks (UL: union_layout) (𝔄l: list syn_type) (fbs: list fbyte)
    : list (list fbyte) := fchunks (union_chs UL 𝔄l) fbs.
```

**`union_merge_at`** — The chunks `rc` of a union with the bytes at `o, o + length fb) replaced by [fb` (`design_docs/union-cells-and-byte-prophecies.md`, §6.3) *(typing/bytes_layout.v:1447)*
```coq
Definition union_merge_at (chs: list (nat * nat)) (rc: list (list fbyte)) (o: nat)
    (fb: list fbyte) : list (list fbyte) :=
  zip_with (λ ch c, imap (λ j b,
      if decide (o ≤ ch.1 + j < o + length fb)%nat then default b (fb !! (ch.1 + j - o)%nat)
      else b) c) chs rc.
```

**`union_size`** — The size of the effective layout *(prophecy/syn_type.v:3197)*
```coq
Definition union_size (UL: union_layout) (𝔄l: syn_typel) : nat :=
  (union_lay UL (syn_mty <$> 𝔄l)).(ul_size).
```

**`uniq_bor_fbytes`** — The final fancy bytes of the referent of a unique borrow: the byte component of its prophecy variable (`design_docs/byte-prophecies.md`) *(typing/uniq_util.v:183)*
```coq
Definition uniq_bor_fbytes {𝔄} (m: ~~ (uniq_borₛ 𝔄)) (π : proph_asn) : list fbyte :=
    (π (uniq_prvar (uniq_bor_current m) (uniq_bor_ξi m))).2.1.
```

**`uniq_prvar`** — the prophecy variable of a unique borrow *(prophecy/syn_type.v:689)*
```coq
Definition uniq_prvar {𝔄} (x₀: ~~𝔄) (ξi: positive) : proph_var :=
  PrVar (uniq_cell_tyi x₀) ξi.
```

**`val_own`** — the ownership of a value at a type (its validity and the ownership of its value) *(typing/value_ctx.v:37)*
```coq
Definition val_own {𝔄} (ty: type 𝔄) (x: ~~𝔄) (tid: thread_id) (v: val) : iProp Σ := …
```

**`zst_mty`** — the MiniRust type of zero-sized values *(prophecy/syn_type.v:778)*
```coq
Definition zst_mty : mty := MTuple [] 0 1.
```

**`fields_cons_ty`** — the type of a list of fields with a first field *(typing/struct.v:61)*
```coq
Program Definition fields_cons_ty {𝔄 𝔄l} (ty: type 𝔄) (ty': type (Π! 𝔄l))
    : type (Π! (𝔄 :: 𝔄l)) := …
```

**`fields_nil_ty`** — the type of the empty list of fields *(typing/struct.v:32)*
```coq
Program Definition fields_nil_ty : type (Π! []) := …
```

**`llft_ctx`** — the invariant of the local lifetime logic *(lifetime/lifetime_full.v:220)*
```coq
Definition llft_ctx : iProp Σ.
```

**`llft_logicGS`** — the ghost state of the local lifetime logic *(lifetime/lifetime_full.v:33)*
```coq
Class llft_logicGS Σ := …
```

**`proph_ctx`** — The prophecy context is a Leaf guard, so that it can be combined with other guards *(prophecy/prophecy.v:755)*
```coq
Definition proph_ctx: iProp Σ := …
```

**`struct_offset`** — The offset of field `j` *(typing/bytes_layout.v:703)*
```coq
Definition struct_offset (L: struct_layout) (𝔄l: syn_typel) (j: nat) : nat :=
  default 0%nat (struct_offsets L 𝔄l !! j).
```

**`syn_typei`** — the inhabited syntactic types *(prophecy/syn_type.v:478)*
```coq
Definition syn_typei: Type := {𝔄 | inh_syn_type 𝔄}.
```

**`tuple_cells`** — The regions of the fields of a tuple type, at their offsets *(prophecy/syn_type.v:807)*
```coq
Definition tuple_cells (m : mty) (rs : list cell_region) : cell_region :=
  match m with
  | MTuple fs _ _ => concat (zip_with (λ f r, cells_shift f.1 r) fs rs)
  | _ => []
  end.
```

**`ty_vmty`** — The value-dependent MiniRust type of a value (`syn_vmty`): the type's, for a sized type; the array of its elements, for a slice (see … *(typing/type.v:959)*
```coq
Definition ty_vmty `{!typeG Σ} {𝔄} (ty: type 𝔄) (x: ~~𝔄) : mty :=
  lm_vmty ty.(ty_meta) (syn_pmeta x).
```

**`uniq_cell_tyi`** — The type of the prophecy variable of a unique borrow of current value `x₀` *(prophecy/syn_type.v:687)*
```coq
Definition uniq_cell_tyi {𝔄} (x₀: ~~𝔄) : syn_typei :=
  uniq_cellₛ 𝔄 ↾ to_inh_syn_type (uniq_cell_dflt (@vπ 𝔄 x₀ inhabitant)).
```

**`proph_ghost_tyi`** — the type of the prophecy variable of a value of `proph_ghostₛ 𝔄`: `ghostₛ 𝔄`, inhabited by the witness `x₀` *(prophecy/syn_type.v:516)*
```coq
Definition proph_ghost_tyi {𝔄} (x₀: ~~𝔄) : syn_typei :=
  ghostₛ 𝔄 ↾ to_inh_syn_type (𝔄:=ghostₛ 𝔄) x₀.
```

**`proph_ghost_prvar`** — the prophecy variable of a value `(x₀, ξi)` of `proph_ghostₛ 𝔄` *(prophecy/syn_type.v:518)*
```coq
Definition proph_ghost_prvar {𝔄} (x₀: ~~𝔄) (ξi: positive) : proph_var :=
  PrVar (proph_ghost_tyi x₀) ξi.
```

**`uniq_ctx`** — the invariant of the unique borrows *(typing/uniq_cmra.v:48)*
```coq
Definition uniq_ctx: iProp Σ := …
```

**`val_cells`** — The cells of a MiniRust value `w` in transit (`gtransit`, `typing/gmb_cells.v`): a typed `Load` of the contents of the fancy value `fv` moves the cells out … *(typing/value_ctx.v:35)*
```coq
Definition val_cells (m: mty) (fv: FValue) (w: Value) : iProp Σ := …
```

**`variant_cells`** — The regions of the payloads of an enum type, at their offsets *(prophecy/syn_type.v:813)*
```coq
Definition variant_cells (m : mty) (rs : list cell_region) : cell_region :=
  match m with
  | MEnum vars _ _ _ => concat (zip_with (λ v r, cells_shift v.1.2 r) vars rs)
  | _ => []
  end.
```

**`inh_syn_type'`** — the inhabitedness of a syntactic type, decided (the auxiliary function of `inh_syn_type`) *(prophecy/syn_type.v:286)*
```coq
Fixpoint inh_syn_type' 𝔄 : bool :=
  match 𝔄 with
  | vecₛ 𝔄₀ n => bool_decide (n = 0%nat) || inh_syn_type' 𝔄₀
  | prodₛ 𝔄₀ 𝔄₁ => inh_syn_type' 𝔄₀ && inh_syn_type' 𝔄₁
  | sumₛ 𝔄₀ 𝔄₁ => inh_syn_type' 𝔄₀ || inh_syn_type' 𝔄₁
  | funₛ 𝔄₀ 𝔄₁ => negb (inh_syn_type' 𝔄₀) || inh_syn_type' 𝔄₁
  | xprodₛ 𝔄l | gstructₛ _ _ 𝔄l => forallb inh_syn_type' 𝔄l
  | xsumₛ 𝔄l | enumₛ _ 𝔄l => existsb inh_syn_type' 𝔄l
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ | uniq_borₛ 𝔄₀ | blockedₛ 𝔄₀ | exec_funₛ 𝔄₀ | ghostₛ 𝔄₀ | trackedₛ 𝔄₀
  | invₛ 𝔄₀ | local_invₛ 𝔄₀ | join_handleₛ 𝔄₀ | storableₛ 𝔄₀ | boxₛ 𝔄₀ | dynₛ 𝔄₀
  | proph_ghostₛ 𝔄₀
    => inh_syn_type' 𝔄₀
  | _ => true
  end.
```

**`inh_syn_type`** — the syntactic type is inhabited *(prophecy/syn_type.v:301)*
```coq
Fixpoint inh_syn_type 𝔄 : bool :=
  match 𝔄 with
  | vecₛ 𝔄₀ n => bool_decide (n = 0%nat) || inh_syn_type 𝔄₀
  | prodₛ 𝔄₀ 𝔄₁ => inh_syn_type 𝔄₀ && inh_syn_type 𝔄₁
  | sumₛ 𝔄₀ 𝔄₁ => inh_syn_type 𝔄₀ || inh_syn_type 𝔄₁
  | funₛ 𝔄₀ 𝔄₁ => negb (inh_syn_type' 𝔄₀) || inh_syn_type' 𝔄₁
  | xprodₛ 𝔄l | gstructₛ _ _ 𝔄l => forallb inh_syn_type 𝔄l
  | xsumₛ 𝔄l | enumₛ _ 𝔄l => existsb inh_syn_type 𝔄l
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ | uniq_borₛ 𝔄₀ | trackedₛ 𝔄₀ | boxₛ 𝔄₀ | dynₛ 𝔄₀ => inh_syn_type 𝔄₀
  | exec_funₛ 𝔄₀ | ghostₛ 𝔄₀ | storableₛ 𝔄₀ | invₛ 𝔄₀ | local_invₛ 𝔄₀ | join_handleₛ 𝔄₀
  | proph_ghostₛ 𝔄₀ => inh_syn_type' 𝔄₀
  | _ => true
  end.
```

**`uniq_cell_dflt`** — the default value of the type of the prophecy variable of a unique borrow *(prophecy/syn_type.v:511)*
```coq
Definition uniq_cell_dflt {𝔄} (v: 𝔄) : uniq_cellₛ 𝔄 := (v, ([], (1%positive, (1%positive, 1%positive)))).
```

**`uniq_cellₛ`** — The prophecy variable backing a unique borrow *(prophecy/syn_type.v:510)*
```coq
Definition uniq_cellₛ (𝔄: syn_type) : syn_type := (𝔄 * (fbytesₛ * (positiveₛ * (positiveₛ * positiveₛ))))%ST.
```

**`HForall2_1`** — a relation holds between the elements at the same positions of two heterogeneous lists *(util/fancy_lists.v:564)*
```coq
Inductive HForall2_1 {H: A → A → Type} (Φ: ∀X Y, F X → G Y → H X Y → Prop)
  : ∀{Xl Yl}, hlist F Xl → hlist G Yl → plist2 H Xl Yl → Prop :=
| HForall2_1_nil: HForall2_1 Φ +[] +[] -[]
| HForall2_1_cons {X Y Xl Yl} (x: _ X) (y: _ Y) z (xl: _ Xl) (yl: _ Yl) zl :
    Φ _ _ x y z → HForall2_1 Φ xl yl zl → HForall2_1 Φ (x +:: xl) (y +:: yl) (z -:: zl).
```

**`HForall2_2flip`** — a relation holds between the elements of two heterogeneous lists, both ways (for type equality) *(util/fancy_lists.v:570)*
```coq
Inductive HForall2_2flip {H K: A → A → Type} (Φ: ∀X Y, F X → G Y → H X Y → K Y X → Prop)
  : ∀{Xl Yl}, hlist F Xl → hlist G Yl → plist2 H Xl Yl → plist2 K Yl Xl → Prop :=
| HForall2_2flip_nil: HForall2_2flip Φ +[] +[] -[] -[]
| HForall2_2flip_cons {X Y Xl Yl} (x: _ X) (y: _ Y) z w (xl: _ Xl) (yl: _ Yl) zl wl :
    Φ _ _ x y z w → HForall2_2flip Φ xl yl zl wl →
    HForall2_2flip Φ (x +:: xl) (y +:: yl) (z -:: zl) (w -:: wl).
```

**`Iso`** — an isomorphism of functions (`f` and `g` inverse to each other) *(util/basic.v:15)*
```coq
Class Iso {A B} (f: A → B) (g: B → A) :=
  { #[global] iso_semi_iso_l :: SemiIso f g; #[global] iso_semi_iso_r :: SemiIso g f }.
```

**`SemiIso`** — `g` is a left inverse of `f` *(util/basic.v:10)*
```coq
Class SemiIso {A B} (f: A → B) (g: B → A) := semi_iso: g ∘ f = id.
```

**`TypeLftMorphism`** — a type morphism with lifetimes and outlives-conditions computed from those of its argument *(typing/type.v:1806)*
```coq
Inductive TypeLftMorphism `{!typeG Σ} {𝔄 𝔅} (T: type 𝔄 → type 𝔅) : Prop :=
| type_lft_morphism_add α βs E :
    (∀ty, ⊢ ty_lft (T ty) ≡ₗ α ⊓ ty_lft ty) →
    (∀ty, elctx_interp (T ty).(ty_E) ⊣⊢
      elctx_interp E ∗ elctx_interp ty.(ty_E) ∗ [∗ list] β ∈ βs, β ⊑ ty_lft ty) →
    TypeLftMorphism T
| type_lft_morphism_const α E :
    (∀ty, ⊢ ty_lft (T ty) ≡ₗ α) →
    (∀ty, elctx_interp (T ty).(ty_E) ⊣⊢ elctx_interp E) →
    TypeLftMorphism T.
```

**`fb_plain`** — the plain byte of a fancy byte, if it is not a byte-cell *(prophecy/syn_type.v:1050)*
```coq
Definition fb_plain (fb : fbyte) : option AbstractByte :=
  match fb with inl _ => None | inr b => Some b end.
```

**`fbs_decode`** — the fancy bytes are plain and decode to the value at the MiniRust type *(prophecy/pbrel.v:122)*
```coq
Definition fbs_decode (m: mty) (fbs: list fbyte) (w: Value) : Prop :=
  ∃ bs, fbs = inr <$> bs ∧ decode_value m bs = Some w.
```

**`invctx_elt`** — the elements of invariant contexts *(typing/inv_context.v:12)*
```coq
Inductive invctx_elt : Type :=
  | InvCtx_open (κ: lft).
```

**`invctx_elt_unwrap`** — the lifetime of an element of an invariant context *(typing/inv_context.v:33)*
```coq
Definition invctx_elt_unwrap (elt: invctx_elt) : lft :=
    match elt with InvCtx_open κ => κ end.
```

**`lft_open`** — the open tokens that keep `κ` alive *(typing/lft_count.v:48)*
```coq
Definition lft_open κ (xl: list lkey) : iProp Σ := …
```

**`p2replicate`** — a product list over two lists of indices with `n` copies *(util/fancy_lists.v:353)*
```coq
Fixpoint p2replicate {A} {F: A → A → Type} {X Y} n (x: F X Y) : plist2 F (replicate n X) (replicate n Y) :=
  match n with 0 => -[] | S m => x -:: p2replicate m x end.
```

**`pad_plain`** — the bytes outside the fields of a tuple are plain *(prophecy/pbrel.v:52)*
```coq
Definition pad_plain (fs: list (nat * mty)) (fbs: list fbyte) : Prop :=
  ∀ i fb, fbs !! i = Some fb → ¬ in_field fs i → is_plain fb.
```

**`plist_to_vec`** — a product list over `replicate n X` as a vector *(util/fancy_lists.v:211)*
```coq
Fixpoint plist_to_vec {X n} (xl: plist (replicate n X)) : vec (F X) n :=
  match n, xl with 0, _ => [#] | S _, x -:: xl' => x ::: plist_to_vec xl' end.
```

**`proph_interp_of_syn_type`** — the prophetic values of a syntactic type *(prophecy/syn_type.v:193)*
```coq
Fixpoint proph_interp_of_syn_type (𝔄: syn_type) : Type :=
  match 𝔄 with
  | intₛ _ => Z | boolₛ => bool | unitₛ => () | Propₛ => Prop | positiveₛ => positive
  | optionₛ 𝔄₀ => option (proph_interp_of_syn_type 𝔄₀) | listₛ 𝔄₀ => list (proph_interp_of_syn_type 𝔄₀)
  | vecₛ 𝔄₀ n => vec (proph_interp_of_syn_type 𝔄₀) n
  | prodₛ 𝔄₀ 𝔄₁ => proph_interp_of_syn_type 𝔄₀ * proph_interp_of_syn_type 𝔄₁
  | sumₛ 𝔄₀ 𝔄₁ => proph_interp_of_syn_type 𝔄₀ + proph_interp_of_syn_type 𝔄₁
  | xprodₛ 𝔄l => plist proph_interp_of_syn_type 𝔄l
  | xsumₛ 𝔄l => psum proph_interp_of_syn_type 𝔄l
  | at_thin_ptrₛ 𝔄 | uniq_dropₛ 𝔄 => thin_ptr * proph_interp_of_syn_type 𝔄
  | uniq_borₛ 𝔄 => proph_interp_of_syn_type 𝔄 * proph_interp_of_syn_type 𝔄
  | blockedₛ 𝔄₀  => ()
  | ghostₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  | trackedₛ 𝔄₀ => proph_interp_of_syn_type 𝔄₀
  | storableₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀ * (nat * nat) * lft
  | uninit_lmₛ lm => ulm_car (lm_kind (`lm))
  | pcellₛ _ => positive
  | thin_ptrₛ => thin_ptr
  | invₛ 𝔄₀ => namespace * gname * indep_interp_of_syn_type 𝔄₀
  | local_invₛ 𝔄₀ => namespace * indep_interp_of_syn_type 𝔄₀
  | namespaceₛ => namespace
  | funₛ 𝔄₀ 𝔄₁ => indep_interp_of_syn_type 𝔄₀ → indep_interp_of_syn_type 𝔄₁
  | exec_funₛ 𝔄₀ => val * indep_interp_of_syn_type 𝔄₀
  | join_handleₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  | maskₛ => Mask
  | vtable_ptrₛ => thin_ptr * ()
  | gstructₛ _ _ 𝔄l => plist proph_interp_of_syn_type 𝔄l
  | enumₛ _ 𝔄l => psum proph_interp_of_syn_type 𝔄l
  | sliceₛ 𝔄₀ => list (proph_interp_of_syn_type 𝔄₀)
  | rptrₛ _ => thin_ptr * ptr_meta
  (* The chunks of the bytes, and the entries ([design_docs/unions.md], §5.5,
     [design_docs/byte-prophecies.md], §7.1): the final value of a [&mut U] determines the
     final chunks of its bytes. *)
  | unionₛ _ 𝔄l => list (list fbyte) * plist (λ 𝔄, option (proph_interp_of_syn_type 𝔄)) 𝔄l
  (* The location and the fancy bytes of the pointee are current state, not prophecies. *)
  | boxₛ 𝔄₀ => (thin_ptr * list fbyte) * proph_interp_of_syn_type 𝔄₀
  | fbytesₛ => list fbyte
  (* The metadata and the model. *)
  | dynₛ 𝔄₀ => (thin_ptr * mty) * proph_interp_of_syn_type 𝔄₀
  | proph_ghostₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  end.
```

**`psnoc`** — a product list extended with a last component *(util/fancy_lists.v:224)*
```coq
Definition psnoc {A} {F: A → Type} {Xl X} (xl: plist F Xl) (x: F X) : plist F (Xl ++ [X]) :=
  papp (Yl:=[X]) xl (x -:: -[]).
```

**`rest_plain`** — the bytes outside the payload of an enum (and outside the fields) are plain *(prophecy/pbrel.v:50)*
```coq
Definition rest_plain (o n: nat) (fbs: list fbyte) : Prop :=
  ∀ i fb, fbs !! i = Some fb → ¬ (o ≤ i < o + n)%nat → is_plain fb.
```

**`struct_consₛ`** — the map of a struct with a first field, from the maps of the field and of the rest *(prophecy/syn_type.v:2378)*
```coq
Program Definition struct_consₛ {𝔄 𝔄l 𝔅 𝔅l} (L: struct_layout) (f: 𝔄 →ₛ 𝔅)
    (fl: structₛ L 𝔄l →ₛ structₛ L 𝔅l) : (structₛ L (𝔄 :: 𝔄l) →ₛ structₛ L (𝔅 :: 𝔅l)) := …
```

**`struct_relayₛ`** — a struct seen at another layout parameter *(prophecy/syn_type.v:2401)*
```coq
Program Definition struct_relayₛ {𝔄l} (L L': struct_layout) : structₛ L 𝔄l →ₛ structₛ L' 𝔄l := …
```

**`syn_bincl`** — the map preserves fancy byte representations *(prophecy/syn_type.v:2955)*
```coq
Definition syn_bincl {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : Prop := …
```

**`syn_bytes_pres`** — the map preserves plain byte representations *(prophecy/syn_type.v:3013)*
```coq
Definition syn_bytes_pres {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : Prop := …
```

**`ucfields`** — the fields of the valid entries of a union whose types may have cells *(prophecy/pbrel.v:91)*
```coq
Fixpoint ucfields {F : syn_type → Type} (𝔄l : syn_typel) (os : list nat)
    : plist (λ 𝔄, option (F 𝔄)) 𝔄l → list (nat * mty) :=
  match 𝔄l return plist (λ 𝔄, option (F 𝔄)) 𝔄l → list (nat * mty) with
  | [] => λ _, []
  | 𝔄 :: 𝔄l' => λ v,
      (if phd v is Some _ then if syn_nocell 𝔄 then [] else [(nth 0 os 0%nat, syn_mty 𝔄)] else []) ++
      @ucfields F 𝔄l' (tail os) (ptl v)
  end.
```

**`ulm_val`** — the value every byte list of the right length decodes to at the type of an uninitialized block *(lang/minirust.v:4481)*
```coq
Fixpoint ulm_val (lm : layout_meta) (pm : ptr_meta) : Value :=
  match lm with
  | LMSized _ => VTuple []
  | LMSlice _ | LMInvalid _ => if pm is PMLen n then VTuple (replicate n (VTuple [])) else VTuple []
  | LMTail _ hms tm => VTuple (replicate (length hms) (VTuple []) ++ [ulm_val tm pm])
  | LMDyn _ => VTuple []
  end.
```

**`union_fval`** — the fancy value of a union from its chunks *(prophecy/syn_type.v:1119)*
```coq
Definition union_fval (UL : union_layout) (ms : list mty) (cs : list (list fbyte))
    (ovs : list (option (option FValue))) : option FValue := …
```

**`union_offsets`** — the offsets of the fields of the effective layout of a union *(prophecy/syn_type.v:1315)*
```coq
Definition union_offsets (UL: union_layout) (𝔄l: list syn_type) : list nat :=
  (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets).
```

**`ξl`** — the prophecy variables of a value *(prophecy/syn_type.v:619)*
```coq
Fixpoint ξl {𝔄} : ~~𝔄 → list proph_var :=
  match 𝔄 return ~~𝔄 → list proph_var with
  | intₛ _ => λ x , []
  | boolₛ => λ x , []
  | unitₛ => λ x , []
  | Propₛ => λ x , []
  | positiveₛ => λ x , []
  | thin_ptrₛ => λ x , []
  | optionₛ 𝔄₀ => λ x , (match x with Some x0 => (@ξl 𝔄₀ x0) | None => [] end)
  | listₛ 𝔄₀ => λ x , List.concat (fmap (λ x0 , @ξl 𝔄₀ x0) x)
  | vecₛ 𝔄₀ n => λ x , List.concat (fmap (λ x0 , @ξl 𝔄₀ x0) (vec_to_list x))
  | prodₛ 𝔄₀ 𝔄₁ => λ x , (@ξl 𝔄₀ (fst x) ++ @ξl 𝔄₁ (snd x))
  | sumₛ 𝔄₀ 𝔄₁ => λ x , match x with inl x0 => (@ξl 𝔄₀ x0) | inr x1 => (@ξl 𝔄₁ x1) end
  | xprodₛ 𝔄l => λ x , List.concat (plist_to_list (pmap (λ _ x0 , ξl x0) x))
  | xsumₛ 𝔄l => λ x ,
      match to_xsum (psum_map1 (λ _ x0, ξl x0) x) return (list proph_var) with
          xinj _ l => l
      end
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ => λ x , (@ξl 𝔄₀ (snd x))
  | invₛ 𝔄₀  => λ x , []
  | local_invₛ 𝔄₀  => λ x , []
  | uniq_borₛ 𝔄₀  => λ x ,
      (match x with
        (l, x₀, ξi, d', g', idx) =>
          let ξ := PrVar (uniq_cellₛ 𝔄₀ ↾ to_inh_syn_type (uniq_cell_dflt (@vπ 𝔄₀ x₀ inhabitant))) ξi in
          ξ :: @ξl 𝔄₀ x₀
      end)
  | blockedₛ 𝔄₀ => λ '(x₀, ξi, ζi) , []
  (*| blockedₛ 𝔄₀  => λ '(x₀, ξi) π , π (PrVar (𝔄₀ ↾ to_inh_syn_type (@vπ 𝔄₀ x₀ inhabitant)) ξi)*)
  | ghostₛ 𝔄₀ => λ x, []
  | trackedₛ 𝔄₀ => λ x, (@ξl 𝔄₀ x)
  | storableₛ 𝔄₀ => λ x , []
  | uninit_lmₛ _ => λ x , []
  | pcellₛ _ => λ x , []
  | funₛ 𝔄₀ 𝔄₁ => λ x , []
  | join_handleₛ 𝔄₀  => λ x , []
  | exec_funₛ 𝔄₀  => λ x , []
  | maskₛ => λ x , []
  | vtable_ptrₛ => λ x , []
  | namespaceₛ => λ x , []
  | gstructₛ _ _ 𝔄l => λ x , List.concat (plist_to_list (pmap (λ _ x0 , ξl x0) x))
  | enumₛ _ 𝔄l => λ x ,
      match to_xsum (psum_map1 (λ _ x0, ξl x0) x) return (list proph_var) with
          xinj _ l => l
      end
  | sliceₛ 𝔄₀ => λ x , List.concat (fmap (λ x0 , @ξl 𝔄₀ x0) x)
  | rptrₛ _ => λ x , []
  | unionₛ _ 𝔄l => λ x ,
      List.concat (plist_to_list (pmap (λ _ o, match o with Some y => ξl y | None => [] end) x.2))
  | boxₛ 𝔄₀ => λ x, @ξl 𝔄₀ x.2
  | fbytesₛ => λ x, []
  | dynₛ 𝔄₀ => λ x, @ξl 𝔄₀ x.2
  | proph_ghostₛ 𝔄₀ => λ x, [proph_ghost_prvar x.1 x.2]
  end.
```

#### Lifetimes and lifetime contexts

**`lft`** — lifetimes: finite sets of atomic lifetimes (intersection is union) *(lifetime/lifetime_full.v:88)*
```coq
Definition lft := gset nat.
```

**`static`** — the static lifetime (the empty intersection) *(typing/lifetime.v:7)*
```coq
Definition static := llft_empty.
```

**`elctx`** — external lifetime contexts: inclusions between lifetimes *(typing/lft_contexts.v:11)*
```coq
Notation elctx := (list elctx_elt).
```

**`llctx`** — local lifetime contexts: local lifetimes with their parents *(typing/lft_contexts.v:25)*
```coq
Notation llctx := (list llctx_elt).
```

**`lctx_lft_incl`** — the lifetime contexts give the inclusion `κ ⊑ κ'` *(typing/lft_contexts.v:117)*
```coq
Definition lctx_lft_incl κ κ' : Prop :=
  llctx_interp L -∗ □ (elctx_interp E -∗ κ ⊑ κ').
```

**`lctx_lft_alive`** — the lifetime contexts guard the aliveness of `κ` *(typing/lft_contexts.v:222)*
```coq
Definition lctx_lft_alive (κ : lft) : Prop :=
  ⊢ lcnt_ctx -∗ llctx_interp L -∗ elctx_interp E -∗ (llctx_interp L &&{↑NllftG}&&> @[κ]).
```

**`elctx_sat`** — the lifetime contexts satisfy the external lifetime context `E'` *(typing/lft_contexts.v:283)*
```coq
Definition elctx_sat E' : Prop :=
  llctx_interp L -∗ □ (elctx_interp E -∗ elctx_interp E').
```

**`lkey`** — the key of a local lifetime: the lifetime and its parents *(typing/lft_count.v:22)*
```coq
Definition lkey : Type := lft * list lft.
```

**`lctx_lft_alive_count`** — opening tokens `κl` that keep `κ` alive changes the local lifetime context from `L` to `L'` (counts increased) *(typing/lft_contexts.v:391)*
```coq
Definition lctx_lft_alive_count (E: elctx) (L: llctx) (κ: lft) (κl: list lkey) (L': llctx)
  : Prop :=
  ⊢ lcnt_ctx -∗ elctx_interp E -∗ llctx_interp L -∗
    llctx_interp L' ∗ lft_open κ κl ∗ lft_open κ κl.
```

**`lcnt_ctx`** — the persistent part of the counting protocol of the local lifetimes *(typing/lft_count.v:41)*
```coq
Definition lcnt_ctx : iProp Σ := …
```

**`invctx`** — invariant contexts: the invariants that may be open *(typing/inv_context.v:19)*
```coq
Inductive invctx : Type :=
  | InvCtx (l: list invctx_elt) (ϝ: lft) (𝛼: invctx_atomic_state) : invctx.
```

**`lctx_ictx_alive`** — the lifetimes of the invariant context are alive *(typing/inv_context.v:78)*
```coq
Definition lctx_ictx_alive (E: elctx) (L: llctx) (I: invctx) : Prop :=
    match I with
      InvCtx ictx_elts ϝ astate =>
        lctx_lft_alive E L ϝ ∧
        ∀ κ : lft, κ ∈ (fmap invctx_elt_unwrap ictx_elts) → lctx_lft_alive E L κ
    end.
```

**`ty_lft`** — the lifetime of a type: the intersection of its lifetimes *(typing/type.v:883)*
```coq
Notation ty_lft ty := (lft_intersect_list ty.(ty_lfts)).
```

**`ty_outlives_E`** — the external lifetime context that a type outlives `κ` *(typing/type.v:1307)*
```coq
Definition ty_outlives_E `{!typeG Σ} {𝔄} (ty: type 𝔄) (κ: lft) : elctx :=
  (λ α, κ ⊑ₑ α) <$> ty.(ty_lfts).
```

#### Type contexts, continuation contexts, specifications

**`path`** — paths (the expressions of places) *(typing/type_context.v:9)*
```coq
Definition path := expr.
```

**`tctx_elt`** — type context elements: a path with an interpretation of its value *(typing/type_context.v:15)*
```coq
Inductive tctx_elt `{!typeG Σ} 𝔄 : Type :=
| TCtx_sem (p: path) (Φ: ~~𝔄 → thread_id → val → iProp Σ).
```

**`tctx`** — type contexts: heterogeneous lists of elements *(typing/type_context.v:18)*
```coq
Notation tctx := (hlist tctx_elt).
```

**`tctx_extract_ctx`** — a type context is extracted from another, with the predicate transformer of the rearrangement *(typing/type_context.v:299)*
```coq
Definition tctx_extract_ctx {𝔄l 𝔅l ℭl} E L (T: tctx 𝔄l)
  (T1: tctx 𝔅l) (T2: tctx ℭl) (tr: predl_trans 𝔅l (𝔄l ++ ℭl)) : Prop :=
  tctx_incl E L T1 (T h++ T2) tr.
```

**`unblock_tctx`** — the type context after the end of the lifetime `κ`: the places blocked at `κ` unblocked *(typing/type_context.v:374)*
```coq
Definition unblock_tctx {𝔄l 𝔄l'} (E: elctx) (L: llctx) (κ: lft) (T: tctx 𝔄l) (T': tctx 𝔄l')
  (f: proph_asn → plist indep_interp_of_syn_type 𝔄l → plist indep_interp_of_syn_type 𝔄l' → Prop) : Prop :=
  ∀G tid xl, Timeless G → llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗ [†κ] -∗
    tctx_interp tid T xl ={⊤}=∗ ∃d xl', ⧖d ∗ |={⊤}▷=> |={⊤}▷=>^(d*(d+1)) |={⊤}=>
      G ∗ tctx_interp tid T' xl' ∗ ⟨π, f π xl xl'⟩.
```

**`resolve_unblock_tctx`** — the resolution of a type context before the unblocking at `κ` *(typing/type_context.v:331)*
```coq
Definition resolve_unblock_tctx {𝔄l 𝔅l} (E: elctx) (L: llctx) (κ: lft)
    (T: tctx 𝔄l) (T': tctx 𝔅l) (tr: predl_trans 𝔄l 𝔅l) : Prop :=
  ∀G tid xl post mask, Timeless G → llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ elctx_interp E -∗ 
    (G &&{↑NllftG}&&> llctx_interp L) -∗ G -∗
    tctx_interp tid T xl -∗ ⟨π, tr post xl mask π⟩ ={⊤}=∗
      ∃d xl', ⧖d ∗ |={⊤}▷=>^(d*(d+1)) |={⊤}=>
        G ∗ tctx_interp tid T' xl' ∗ ⟨π, post xl' mask π⟩.
```

**`typed_inv_instr`** — typing of an instruction that keeps the local lifetime context *(typing/programs.v:381)*
```coq
Notation typed_inv_instr E L I T e I' T' tr := (typed_ctx_instr E L I T e L I' T' tr).
```

**`cctx`** — continuation contexts *(typing/cont_context.v:37)*
```coq
Notation cctx 𝔄 := (list (cctx_elt 𝔄)).
```

**`csig`** — a signature of a continuation: lifetime context, invariant context, type context of the arguments, transformer *(typing/cont.v:65)*
```coq
Record csig 𝔇 n := CSig {
  cs_L: llctx;
  cs_I: invctx;
  cs_Al: syn_typel;
  cs_T: vec val n → tctx cs_Al;
  cs_tr: predl_trans' cs_Al 𝔇;
}.
```

**`csigs_cctx`** — the entries of a continuation typed at several signatures *(typing/cont.v:81)*
```coq
Definition csigs_cctx {𝔇 n} (k: val) (S: list (csig 𝔇 n)) : cctx 𝔇 :=
  (λ s, k ◁cont{s.(cs_L), s.(cs_I), s.(cs_T)} s.(cs_tr)) <$> S.
```

**`Mask`** — masks of invariant namespaces *(prophecy/syn_type.v:9)*
```coq
Definition Mask := coPset.
```

**`proph_asn`** — prophecy assignments: a value for each prophecy variable *(prophecy/syn_type.v:493)*
```coq
Definition proph_asn := ∀ξ: proph_var, ξ.(pv_ty).
```

**`pred'`** — predicates over a value, a mask and a prophecy assignment *(typing/type_context.v:21)*
```coq
Notation pred' A := (A → Mask → proph_asn → Prop) (only parsing).
```

**`predl`** — predicates over the values of a type context *(typing/type_context.v:22)*
```coq
Notation predl 𝔄l := (pred' (plist indep_interp_of_syn_type 𝔄l)).
```

**`predl_trans`** — predicate transformers between the values of two type contexts *(typing/type_context.v:23)*
```coq
Notation predl_trans 𝔄l 𝔅l := (predl 𝔅l → predl 𝔄l).
```

**`predl_trans'`** — predicate transformers from a predicate on one value *(typing/type_context.v:24)*
```coq
Notation predl_trans' 𝔄l 𝔅 := (pred' (~~𝔅) → predl 𝔄l).
```

**`trans_upper`** — a predicate transformer on the upper part of a split type context *(typing/type_context.v:51)*
```coq
Definition trans_upper {𝔄l 𝔅l ℭl} (tr: predl_trans 𝔄l 𝔅l)
  : predl_trans (𝔄l ++ ℭl) (𝔅l ++ ℭl) := λ post acl,
  let '(al, cl) := psep acl in tr (λ bl, post (bl -++ cl)) al.
```

**`fn_spec`** — function specifications: the precondition from the postconditions of the return and unwind paths *(typing/function.v:96)*
```coq
Notation fn_spec 𝔄l 𝔅 ℭ := ((~~ℭ) → pred' (~~𝔅) → (Mask → proph_asn → Prop) → predl 𝔄l).
```

#### Syntactic types and their layouts

**`syn_type`** — syntactic types: the shapes of the values of types *(prophecy/syn_type.v:14)*
```coq
Inductive syn_type := intₛ (_: IntType) | boolₛ | unitₛ | Propₛ | positiveₛ
| optionₛ (_: syn_type) | listₛ (_: syn_type) | vecₛ (_: syn_type) (_: nat)
| prodₛ (_ _: syn_type) | sumₛ (_ _: syn_type)
| xprodₛ (_: list syn_type) | xsumₛ (_: list syn_type)
| at_thin_ptrₛ (_: syn_type)
| uniq_borₛ (_: syn_type)
| blockedₛ (_: syn_type)
| ghostₛ (_: syn_type)
| trackedₛ (_: syn_type)
| storableₛ (_: syn_type)
| invₛ (_: syn_type)
| local_invₛ (_: syn_type)
| pcellₛ (_: wf_lm)
| namespaceₛ
| uninit_lmₛ (_: wf_ulm)
| thin_ptrₛ
| funₛ (_: syn_type) (_: syn_type)
| exec_funₛ (_: syn_type)
| join_handleₛ (_: syn_type)
| maskₛ
| gstructₛ (_: struct_layout) (_: bool) (_: list syn_type)
| enumₛ (_: enum_layout) (_: list syn_type)
| sliceₛ (_: syn_type)
| rptrₛ (_: meta_kind)
| unionₛ (_: union_layout) (_: list syn_type)
| boxₛ (_: syn_type)
| fbytesₛ
| dynₛ (_: syn_type)
| vtable_ptrₛ
| uniq_dropₛ (_: syn_type)
| proph_ghostₛ (_: syn_type)
.
```

**`syn_typel`** — lists of syntactic types *(prophecy/syn_type.v:114)*
```coq
Notation syn_typel := (list syn_type).
```

**`indep_interp_of_syn_type`** — the concrete values of a syntactic type (`~~𝔄`) *(prophecy/syn_type.v:152)*
```coq
Fixpoint indep_interp_of_syn_type (𝔄: syn_type) : Type :=
  match 𝔄 with
  | intₛ _ => Z | boolₛ => bool | unitₛ => () | Propₛ => Prop | positiveₛ => positive
  | optionₛ 𝔄₀ => option (indep_interp_of_syn_type 𝔄₀) | listₛ 𝔄₀ => list (indep_interp_of_syn_type 𝔄₀)
  | vecₛ 𝔄₀ n => vec (indep_interp_of_syn_type 𝔄₀) n
  | prodₛ 𝔄₀ 𝔄₁ => indep_interp_of_syn_type 𝔄₀ * indep_interp_of_syn_type 𝔄₁
  | sumₛ 𝔄₀ 𝔄₁ => indep_interp_of_syn_type 𝔄₀ + indep_interp_of_syn_type 𝔄₁
  | xprodₛ 𝔄l => plist indep_interp_of_syn_type 𝔄l
  | xsumₛ 𝔄l => psum indep_interp_of_syn_type 𝔄l
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ => thin_ptr * indep_interp_of_syn_type 𝔄₀
  | uniq_borₛ 𝔄₀  => thin_ptr * indep_interp_of_syn_type 𝔄₀ * positive * nat * nat * Idx
  | blockedₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀ * positive * positive  (* first elem is only to show inhabitness *)
  | ghostₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  | trackedₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  | storableₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀ * (nat * nat) * lft
  | invₛ 𝔄₀ => namespace * gname * indep_interp_of_syn_type 𝔄₀
  | local_invₛ 𝔄₀ => namespace * indep_interp_of_syn_type 𝔄₀
  | namespaceₛ => namespace
  | uninit_lmₛ lm => ulm_car (lm_kind (`lm))
  | pcellₛ _ => positive
  | thin_ptrₛ => thin_ptr
  | funₛ 𝔄₀ 𝔄₁ => (indep_interp_of_syn_type 𝔄₀ → indep_interp_of_syn_type 𝔄₁)
  | exec_funₛ 𝔄₀ => val * indep_interp_of_syn_type 𝔄₀
  | join_handleₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀
  | maskₛ => Mask
  | vtable_ptrₛ => thin_ptr * ()
  | gstructₛ _ _ 𝔄l => plist indep_interp_of_syn_type 𝔄l
  | enumₛ _ 𝔄l => psum indep_interp_of_syn_type 𝔄l
  | sliceₛ 𝔄₀ => list (indep_interp_of_syn_type 𝔄₀)
  | rptrₛ _ => thin_ptr * ptr_meta
  | unionₛ _ 𝔄l => list (list fbyte) * plist (λ 𝔄, option (indep_interp_of_syn_type 𝔄)) 𝔄l
  | boxₛ 𝔄₀ => (thin_ptr * list fbyte) * indep_interp_of_syn_type 𝔄₀
  | fbytesₛ => list fbyte
  (* The metadata, the fancy value of the concrete value, the depth of its ownership and the
     model ([typing/dyn.v]). *)
  | dynₛ 𝔄₀ => (thin_ptr * mty) * FValue * (nat * nat) * indep_interp_of_syn_type 𝔄₀
  | proph_ghostₛ 𝔄₀ => indep_interp_of_syn_type 𝔄₀ * positive
  end.
```

**`vπ`** — the prophetic value of a concrete value at a prophecy assignment *(prophecy/syn_type.v:525)*
```coq
Fixpoint vπ {𝔄} : ~~𝔄 → proph_asn → 𝔄 :=
  match 𝔄 return ~~𝔄 → proph_asn → 𝔄 with
  | intₛ _ => λ x π , x
  | boolₛ => λ x π , x
  | unitₛ => λ x π , x
  | Propₛ => λ x π , x
  | positiveₛ => λ x π , x
  | thin_ptrₛ => λ x π , x
  | optionₛ 𝔄₀ => λ x π , (match x with Some x0 => Some (@vπ 𝔄₀ x0 π) | None => None end)
  | listₛ 𝔄₀ => λ x π , fmap (λ x0 , @vπ 𝔄₀ x0 π) x
  | vecₛ 𝔄₀ n => λ x π , vmap (λ x0 , @vπ 𝔄₀ x0 π) x
  | prodₛ 𝔄₀ 𝔄₁ => λ x π , (@vπ 𝔄₀ (fst x) π, @vπ 𝔄₁ (snd x) π)
  | sumₛ 𝔄₀ 𝔄₁ => λ x π , match x with inl x0 => inl (@vπ 𝔄₀ x0 π) | inr x1 => inr (@vπ 𝔄₁ x1 π) end
  | xprodₛ 𝔄l => λ x π , pmap (λ _ x0 , vπ x0 π) x
  | xsumₛ 𝔄l => λ x π , psum_map1 (λ _ x0, vπ x0 π) x
  | at_thin_ptrₛ 𝔄₀ | uniq_dropₛ 𝔄₀ => λ x π , (fst x, @vπ 𝔄₀ (snd x) π)
  | invₛ 𝔄₀  => λ x π , (fst (fst x), snd (fst x), snd x)
  | local_invₛ 𝔄₀  => λ x π , (fst x, snd x)
  | uniq_borₛ 𝔄₀  => λ x π ,
      (match x with
        (l, x₀, ξi, d', g', idx) =>
          (@vπ 𝔄₀ x₀ π,
           (π (PrVar (uniq_cellₛ 𝔄₀ ↾ to_inh_syn_type (uniq_cell_dflt (@vπ 𝔄₀ x₀ inhabitant))) ξi)).1)
      end)
  | blockedₛ 𝔄₀ => λ '(x₀, ξi, ζi) π , ()
  (*| blockedₛ 𝔄₀  => λ '(x₀, ξi) π , π (PrVar (𝔄₀ ↾ to_inh_syn_type (@vπ 𝔄₀ x₀ inhabitant)) ξi)*)
  | ghostₛ 𝔄₀ => λ x π, x
  | trackedₛ 𝔄₀ => λ x π, (@vπ 𝔄₀ x π)
  | storableₛ 𝔄₀ => λ x π, x
  | uninit_lmₛ _ => λ x π, x
  | pcellₛ _ => λ x π, x
  | funₛ 𝔄₀ 𝔄₁ => λ x π, x
  | join_handleₛ 𝔄₀  => λ x π , x
  | exec_funₛ 𝔄₀  => λ x π , x
  | maskₛ => λ x π, x
  | vtable_ptrₛ => λ x π, x
  | namespaceₛ => λ x π, x
  | gstructₛ _ _ 𝔄l => λ x π , pmap (λ _ x0 , vπ x0 π) x
  | enumₛ _ 𝔄l => λ x π , psum_map1 (λ _ x0, vπ x0 π) x
  | sliceₛ 𝔄₀ => λ x π , fmap (λ x0 , @vπ 𝔄₀ x0 π) x
  | rptrₛ _ => λ x π , x
  | unionₛ _ 𝔄l => λ x π ,
      (x.1, pmap (λ _ o, match o with Some y => Some (vπ y π) | None => None end) x.2)
  | boxₛ 𝔄₀ => λ x π, (x.1, @vπ 𝔄₀ x.2 π)
  | fbytesₛ => λ x π, x
  | dynₛ 𝔄₀ => λ x π, (x.1.1.1, @vπ 𝔄₀ x.2 π)
  | proph_ghostₛ 𝔄₀ => λ x π, π (proph_ghost_prvar x.1 x.2)
  end.
```

**`structₛ`** — the syntactic type of a struct (without an unsized tail) *(prophecy/syn_type.v:100)*
```coq
Notation structₛ L 𝔄l := (gstructₛ L false 𝔄l).
```

**`tstructₛ`** — the syntactic type of a struct with an unsized tail *(prophecy/syn_type.v:101)*
```coq
Notation tstructₛ L 𝔄l := (gstructₛ L true 𝔄l).
```

**`arrayₛ`** — the syntactic type of an array: a struct of `n` elements *(typing/bytes_layout.v:919)*
```coq
Notation arrayₛ n 𝔄 := (structₛ (array_lay n 𝔄) (replicate n 𝔄%ST)).
```

**`fbyte`** — fancy bytes: a byte-cell or a plain byte *(prophecy/syn_type.v:118)*
```coq
Notation fbyte := (positive + AbstractByte)%type.
```

**`syn_bsize`** — the size in bytes of a syntactic type *(prophecy/syn_type.v:1303)*
```coq
Definition syn_bsize (𝔄: syn_type) : nat := mty_size (syn_mty 𝔄).
```

**`syn_align`** — the alignment of a syntactic type *(prophecy/syn_type.v:1304)*
```coq
Definition syn_align (𝔄: syn_type) : nat := mty_align (syn_mty 𝔄).
```

**`syn_layout`** — the size and alignment of a syntactic type *(prophecy/syn_type.v:1308)*
```coq
Definition syn_layout (𝔄: syn_type) : nat * nat := (syn_bsize 𝔄, syn_align 𝔄).
```

**`syn_val`** — the MiniRust value of a concrete value, if any *(prophecy/syn_type.v:1124)*
```coq
Fixpoint syn_val {𝔄} : ~~𝔄 → option Value :=
  match 𝔄 return ~~𝔄 → option Value with
  | intₛ it => λ z, if decide (int_in_range it z) then Some (VInt z) else None
  | boolₛ => λ b, Some (VBool b)
  | thin_ptrₛ => λ l, if decide (ptr_valid l) then Some (VPtr l) else None
  | at_thin_ptrₛ _ | uniq_dropₛ _ => λ x, ptr_val x.1 (syn_pmeta x.2)
  | vtable_ptrₛ => λ x, ptr_val x.1 PMThin
  | boxₛ _ => λ x, ptr_val x.1.1 (syn_pmeta x.2)
  | uniq_borₛ _ => λ x, match x with (l, x0, _, _, _, _) => ptr_val l (syn_pmeta x0) end
  | exec_funₛ _ => λ _, None
  | pcellₛ _ => λ _, None
  | sliceₛ _ | dynₛ _ => λ _, None
  | uninit_lmₛ lm => λ _, if lm_sized (`lm) then Some (VTuple []) else None
  | rptrₛ k => λ x, if decide (pm_kind x.2 = k) then ptr_val x.1 x.2 else None
  | gstructₛ _ _ 𝔄l => λ x, VTuple <$> mapM id (plist_to_list (pmap (λ _ x0, syn_val x0) x))
  | enumₛ _ 𝔄l => λ x,
      match to_xsum (psum_map1 (λ _ x0, syn_val x0) x) return option Value with
        xinj i ov => VVariant (Z.of_nat (fin_to_nat i)) <$> ov
      end
  | unionₛ UL 𝔄l => λ x,
      cs ← mapM (mapM fb_plain) x.1;
      union_val UL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) cs
        (plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_val y) | None => None end) x.2))
  | _ => λ _, Some (VTuple [])
  end.
```

**`syn_fval`** — the fancy value of a concrete value (a cell is its group) *(prophecy/syn_type.v:1160)*
```coq
Fixpoint syn_fval {𝔄} : ~~𝔄 → option FValue :=
  match 𝔄 return ~~𝔄 → option FValue with
  | pcellₛ _ => λ g, Some (FVCell g)
  | uninit_lmₛ lm => λ x, Some (ulm_fval (`lm) (ulm_pmeta _ x))
  | dynₛ _ => λ x, Some (FVDyn x.1.1.1.1 x.1.1.1.2 x.1.1.2)
  | sliceₛ 𝔄₀ => λ xs, FVTuple <$> mapM (@syn_fval 𝔄₀) xs
  | gstructₛ L u 𝔄l => λ x,
      (λ fvs, fv_tag (@syn_pmeta (gstructₛ L u 𝔄l) x) (FVTuple (fv_top <$> fvs))) <$>
        mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) x))
  | enumₛ _ 𝔄l => λ x,
      match to_xsum (psum_map1 (λ _ x0, syn_fval x0) x) return option FValue with
        xinj i ofv => FVVariant (Z.of_nat (fin_to_nat i)) <$> ofv
      end
  | unionₛ UL 𝔄l => λ x,
      union_fval UL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l) x.1
        (plist_to_list (pmap (λ _ o, match o with
           Some y => Some (syn_fval y) | None => None end) x.2))
  | 𝔄 => λ x, fv_lift <$> @syn_val 𝔄 x
  end.
```

**`syn_fbytes`** — the fancy bytes represent the value, with the cells of the regions `R` *(prophecy/syn_type.v:2627)*
```coq
Definition syn_fbytes {𝔄} (R: gmap positive (mty * list positive)) (x: ~~𝔄)
    (fbs: list (positive + abyte)) : Prop :=
  length fbs = syn_bsize 𝔄 ∧ ∃ fv, syn_fval x = Some fv ∧ frepr R (syn_mty 𝔄) fbs fv.
```

**`sem_pmeta`** — the pointer metadata of a prophetic value *(prophecy/syn_type.v:1547)*
```coq
Fixpoint sem_pmeta {𝔄} : 𝔄 → ptr_meta :=
  match 𝔄 return 𝔄 → ptr_meta with
  | sliceₛ _ => λ xs, PMLen (length xs)
  | pcellₛ lm => λ g, pcell_pmeta (lm_kind (`lm)) g
  | uninit_lmₛ lm => ulm_pmeta (lm_kind (`lm))
  | dynₛ _ => λ x, PMVtable x.1.1 x.1.2
  | gstructₛ _ u 𝔄l => λ x,
      if u then default PMThin (last (plist_to_list (pmap (λ 𝔅 x0, @sem_pmeta 𝔅 x0) x)))
      else PMThin
  | _ => λ _, PMThin
  end.
```

**`pbrel`** — the prophetic value is represented by the fancy bytes *(prophecy/pbrel.v:125)*
```coq
Fixpoint pbrel {𝔄} : 𝔄 → list fbyte → Prop :=
  match 𝔄 return 𝔄 → list fbyte → Prop with
  | intₛ it => λ z fbs, fbs_decode (MInt it) fbs (VInt z)
  | boolₛ => λ b fbs, fbs_decode MBool fbs (VBool b)
  | thin_ptrₛ => λ l fbs, fbs_decode (ptr_mty MKThin) fbs (VPtr l)
  | exec_funₛ _ => λ _ fbs, ∃ w, fbs_decode (ptr_mty MKThin) fbs w
  | at_thin_ptrₛ 𝔅 | uniq_dropₛ 𝔅 => λ v fbs, fbs_decode (ptr_mty (syn_kind 𝔅)) fbs (ptr_value v.1 (sem_pmeta v.2))
  | boxₛ 𝔅 => λ v fbs, fbs_decode (ptr_mty (syn_kind 𝔅)) fbs (ptr_value v.1.1 (sem_pmeta v.2))
  | uniq_borₛ 𝔅 => λ v fbs, ∃ l, fbs_decode (ptr_mty (syn_kind 𝔅)) fbs (ptr_value l (sem_pmeta v.1))
  | rptrₛ k => λ v fbs, fbs_decode (ptr_mty k) fbs (ptr_value v.1 v.2)
  | vtable_ptrₛ => λ v fbs, fbs_decode (MPtr PTVTablePtr) fbs (ptr_value v.1 PMThin)
  | uninit_lmₛ lm => λ x fbs, ∃ bs, fbs = inr <$> bs ∧
      length bs = mty_size (lm_vmty (`lm) (ulm_pmeta (lm_kind (`lm)) x))
  | pcellₛ lm => λ g fbs, ∃ cs, fbs = inl <$> cs ∧
      length cs = mty_size (lm_vmty (`lm) (pcell_pmeta (lm_kind (`lm)) g))
  | sliceₛ 𝔅 => λ vs fbs, length fbs = (length vs * syn_bsize 𝔅)%nat ∧
      ∀ j v, vs !! j = Some v → pbrel v (list_slice (j * syn_bsize 𝔅) (syn_bsize 𝔅) fbs)
  | gstructₛ L u 𝔄l => λ v fbs,
      match lm_vmty (syn_meta (gstructₛ L u 𝔄l)) (sem_pmeta (𝔄:=gstructₛ L u 𝔄l) v) with
      | MTuple fs sz _ => length fbs = sz ∧ pad_plain fs fbs ∧
          (fix go (𝔄l: list syn_type) (fs: list (nat * mty)) {struct 𝔄l} : plist proph_interp_of_syn_type 𝔄l → Prop :=
             match 𝔄l return plist proph_interp_of_syn_type 𝔄l → Prop with
             | [] => λ _, fs = []
             | 𝔄 :: 𝔄l' => λ v, match fs with
                 | f :: fs' => pbrel (phd v) (list_slice f.1 (mty_size f.2) fbs) ∧ go 𝔄l' fs' (ptl v)
                 | [] => False end
             end) 𝔄l fs v
      | _ => False
      end
  | enumₛ EL 𝔄l => λ v fbs,
      match lm_mty (syn_meta (enumₛ EL 𝔄l)) with
      | MEnum vars d sz _ => length fbs = sz ∧
          (fix go (𝔄l: list syn_type) (k: nat) {struct 𝔄l} : psum proph_interp_of_syn_type 𝔄l → Prop :=
             match 𝔄l return psum proph_interp_of_syn_type 𝔄l → Prop with
             | [] => λ _, False
             | 𝔄 :: 𝔄l' => λ v, match v with
                 | inl a => decode_discr d (fb_erase <$> fbs) = Some (Z.of_nat k) ∧
                     ∃ vm o tg, vars !! k = Some (vm, o, tg) ∧ rest_plain o (mty_size vm) fbs ∧
                       pbrel a (list_slice o (mty_size vm) fbs)
                 | inr v' => go 𝔄l' (S k) v' end
             end) 𝔄l 0%nat v
      | _ => False
      end
  | unionₛ UL 𝔄l => λ v fbs,
      length fbs = syn_bsize (unionₛ UL 𝔄l) ∧
      (∀ i fb, fbs !! i = Some fb → ¬ in_field (ucfields 𝔄l (union_offsets UL 𝔄l) v.2) i → is_plain fb) ∧
      v.1 = union_fchunks UL 𝔄l fbs ∧
      (fix go (𝔅l: list syn_type) (os: list nat) {struct 𝔅l}
           : plist (λ 𝔅, option (proph_interp_of_syn_type 𝔅)) 𝔅l → Prop :=
         match 𝔅l return plist (λ 𝔅, option (proph_interp_of_syn_type 𝔅)) 𝔅l → Prop with
         | [] => λ _, True
         | 𝔅 :: 𝔅l' => λ v,
             (∀ y, phd v = Some y → pbrel y (list_slice (nth 0 os 0%nat) (syn_bsize 𝔅) fbs)) ∧
             go 𝔅l' (tail os) (ptl v)
         end) 𝔄l (union_offsets UL 𝔄l) v.2
  (* A trait object: the bytes of its concrete value, of which the model only fixes the
     number. *)
  | dynₛ _ => λ v fbs, length fbs = mty_size (vtable_mty v.1.2)
  | _ => λ _ fbs, fbs = []
  end.
```

**`union_offset`** — the offset of field `i` of a union in its effective layout *(prophecy/syn_type.v:2735)*
```coq
Definition union_offset (UL: union_layout) (𝔄l: syn_typel) (i: nat) : nat :=
  nth i (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) 0%nat.
```

**`struct_offsets`** — the offsets of the fields of a struct *(typing/lstate.v:314)*
```coq
Definition struct_offsets (L: struct_layout) (𝔄l: syn_typel) : list nat :=
  (struct_lay L (syn_mty <$> 𝔄l)).(sl_offsets).
```

**`struct_size`** — the size of a struct *(typing/bytes_layout.v:696)*
```coq
Definition struct_size (L: struct_layout) (𝔄l: syn_typel) : nat :=
  (struct_lay L (syn_mty <$> 𝔄l)).(sl_size).
```

**`enum_ly`** — the effective layout of an enum *(typing/lstate.v:309)*
```coq
Definition enum_ly (EL: enum_layout) (𝔄l: syn_typel) : enum_layout :=
  enum_lay EL (syn_mty <$> 𝔄l) (syn_pbytes <$> 𝔄l).
```

**`tstruct_lay`** — the effective head layout of a struct with an unsized tail *(typing/tstruct_ty.v:30)*
```coq
Notation tstruct_lay L 𝔄l := (struct_hlay L (syn_mty <$> 𝔄l)).
```

#### Maps between syntactic types

**`Isoₛ`** — an isomorphism of syntactic types (preserving byte representations) *(prophecy/syn_type.v:3029)*
```coq
Class Isoₛ {𝔄 𝔅 : syn_type} (f : 𝔄 →ₛ 𝔅) (g : 𝔅 →ₛ 𝔄) := {
    syn_iso : Iso (syn_type_morphism_fn f) (syn_type_morphism_fn g) ;
    syn_iso_proph : Iso (syn_type_morphism_proph_fn f) (syn_type_morphism_proph_fn g) ;
    syn_iso_bytes : syn_bytes_pres f ;
    syn_iso_bincl : syn_bincl f ;
    (* An isomorphism keeps the trait-object metadata of a value. *)
    syn_iso_vtables x : syn_vtables (f ~~$ₛ x) = syn_vtables x ;
    syn_iso_check σ x fv' w :
      syn_fval (f ~~$ₛ x) = Some fv' → fv_agree (syn_mty 𝔅) fv' w →
      ∃ fv v, syn_fval x = Some fv ∧ fv_agree (syn_mty 𝔄) fv v ∧
        (check_value σ (syn_mty 𝔄) v → check_value σ (syn_mty 𝔅) w) ;
    syn_iso_nsafe : mty_nsafe (syn_mty 𝔄) ≤ mty_nsafe (syn_mty 𝔅) ;
}.
```

**`idₛ`** — the identity map of a syntactic type *(prophecy/syn_type.v:2302)*
```coq
Program Definition idₛ {𝔄} : 𝔄 →ₛ 𝔄 := …
```

**`at_thin_ptr_mapₛ`** — the map of a located value (shared references), from a map of its pointee *(prophecy/syn_type.v:2322)*
```coq
Program Definition at_thin_ptr_mapₛ {𝔄 𝔄'} (f : 𝔄 →ₛ 𝔄') : ((at_thin_ptrₛ 𝔄) →ₛ (at_thin_ptrₛ 𝔄')) := …
```

**`struct_mapₛ`** — the field-wise map of structs *(prophecy/syn_type.v:2391)*
```coq
Fixpoint struct_mapₛ {𝔄l 𝔅l} (L: struct_layout) :
  (plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) → (structₛ L 𝔄l →ₛ structₛ L 𝔅l) :=
  match 𝔄l, 𝔅l with
  | [], [] => λ _, idₛ
  | _::_, _::_ => λ '(f -:: fl'), struct_consₛ L f (struct_mapₛ L fl')
  | _, _ => absurd
  end.
```

**`enum_mapₛ`** — the variant-wise map of enums *(prophecy/syn_type.v:2447)*
```coq
Program Definition enum_mapₛ {𝔄l 𝔅l} (EL: enum_layout) (fl : plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l)
    : enumₛ EL 𝔄l →ₛ enumₛ EL 𝔅l := …
```

**`slice_mapₛ`** — the element-wise map of slices *(typing/slice_subtype.v:23)*
```coq
Program Definition slice_mapₛ {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) : sliceₛ 𝔄 →ₛ sliceₛ 𝔅 := …
```

**`array_mapₛ`** — the element-wise map of arrays *(typing/slice_ty.v:105)*
```coq
Definition array_mapₛ {𝔄 𝔅} n (f: 𝔄 →ₛ 𝔅) : arrayₛ n 𝔄 →ₛ arrayₛ n 𝔅 :=
  struct_relayₛ (array_lay n 𝔄) (array_lay n 𝔅) ∘ₛ struct_mapₛ (array_lay n 𝔄) (p2replicate n f).
```

**`uninit_pair_layout`** — the struct layout of two uninitialized parts with no padding *(typing/uninit.v:87)*
```coq
Definition uninit_pair_layout (m n a: nat) : struct_layout := SL [0; m] (m + n) a.
```

**`uninit_split_structₛ`** — the map splitting an uninitialized block into a pair of blocks *(typing/uninit.v:113)*
```coq
Program Definition uninit_split_structₛ {m n a} :
    uninitₛ (m + n) a →ₛ structₛ (uninit_pair_layout m n a) [uninitₛ m a; uninitₛ n a] := …
```

**`uninit_join_structₛ`** — the map joining a pair of uninitialized blocks into one *(typing/uninit.v:105)*
```coq
Program Definition uninit_join_structₛ {m n a} :
    structₛ (uninit_pair_layout m n a) [uninitₛ m a; uninitₛ n a] →ₛ uninitₛ (m + n) a := …
```

#### Semantic types

**`typeG`** — the ghost state of the type system *(typing/type.v:27)*
```coq
Class typeG Σ := …
```

**`typel`** — lists of types (heterogeneous) *(typing/type.v:1305)*
```coq
Notation typel := (hlist type).
```

**`TypeContractive`** — a type constructor is contractive (for recursive types) *(typing/type.v:1924)*
```coq
Class TypeContractive `{!typeG Σ} {𝔄 𝔅} (T: type 𝔄 → type 𝔅) : Prop := {
  type_contractive_type_lft_morphism : TypeLftMorphism T;
  type_contractive_ty_gho_own n ty ty' :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
    (∀vπ d g tid, dist_later n (ty.(ty_gho_own) vπ d g tid) (ty'.(ty_gho_own) vπ d g tid)) →
    (∀vπ d g tid, dist_later n (ty.(ty_gho_pers) vπ d g tid) (ty'.(ty_gho_pers) vπ d g tid)) →
    (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{n}≡ ty'.(ty_shr) κ vπ d g tid) →
    (∀vπ d g tid, (T ty).(ty_gho_own) vπ d g tid ≡{n}≡ (T ty').(ty_gho_own) vπ d g tid);
  type_contractive_ty_gho_pers n ty ty' :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
    (∀vπ d g tid, dist_later n (ty.(ty_gho_own) vπ d g tid) (ty'.(ty_gho_own) vπ d g tid)) →
    (∀vπ d g tid, dist_later n (ty.(ty_gho_pers) vπ d g tid) (ty'.(ty_gho_pers) vπ d g tid)) →
    (∀κ vπ d g tid, ty.(ty_shr) κ vπ d g tid ≡{n}≡ ty'.(ty_shr) κ vπ d g tid) →
    (∀vπ d g tid, (T ty).(ty_gho_pers) vπ d g tid ≡{n}≡ (T ty').(ty_gho_pers) vπ d g tid);
  (* The ownership predicates are only required to be (n-2)-close here. *)
  type_contractive_ty_shr n ty ty' :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    elctx_interp ty.(ty_E) ≡ elctx_interp ty'.(ty_E) →
    (∀vπ d g tid, dist_later (pred n) (ty.(ty_gho_own) vπ d g tid) (ty'.(ty_gho_own) vπ d g tid)) →
    (∀vπ d g tid, dist_later (pred n) (ty.(ty_gho_pers) vπ d g tid) (ty'.(ty_gho_pers) vπ d g tid)) →
    (∀κ vπ d g tid, dist_later n (ty.(ty_shr) κ vπ d g tid) (ty'.(ty_shr) κ vπ d g tid)) →
    (∀κ vπ d g tid, (T ty).(ty_shr) κ vπ d g tid ≡{n}≡ (T ty').(ty_shr) κ vπ d g tid);
}.
```

**`ty_mty`** — the MiniRust type of a type *(typing/type.v:901)*
```coq
Definition ty_mty `{!typeG Σ} {𝔄} (ty: type 𝔄) : mty := lm_mty ty.(ty_meta).
```

**`ty_bsize`** — the size in bytes of a type *(typing/type.v:950)*
```coq
Definition ty_bsize `{!typeG Σ} {𝔄} (ty: type 𝔄) : nat := mty_size (ty_mty ty).
```

**`ty_align`** — the alignment of a type *(typing/type.v:953)*
```coq
Definition ty_align `{!typeG Σ} {𝔄} (ty: type 𝔄) : nat := mty_align (ty_mty ty).
```

**`ty_bytes`** — the bytes represent the value of a type *(typing/type.v:1033)*
```coq
Definition ty_bytes `{!typeG Σ} {𝔄} (ty: type 𝔄) (x: ~~𝔄) (bs: list abyte) : Prop :=
  ∃ v, ty.(ty_val) x = Some v ∧ decode_value (ty_mty ty) bs = Some v.
```

**`resolvel`** — the resolutions of a list of types *(typing/type.v:2236)*
```coq
Definition resolvel `{!typeG Σ} {𝔄l} (E: elctx) (L: llctx) (tyl: typel 𝔄l)
                 (Φl: plist (λ 𝔄, ~~ 𝔄 → proph_asn → Prop) 𝔄l) : Prop :=
  HForall_1 (λ _, resolve E L) tyl Φl.
```

**`subtypel`** — element-wise subtyping of lists of types *(typing/type.v:2369)*
```coq
Definition subtypel `{!typeG Σ} {𝔄l 𝔅l} E L (tyl: typel 𝔄l) (tyl': typel 𝔅l)
  (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) : Prop :=
  HForall2_1 (λ _ _ ty ty' f, subtype E L ty ty' f) tyl tyl' fl.
```

**`eqtypel`** — element-wise type equality of lists of types *(typing/type.v:2372)*
```coq
Definition eqtypel `{!typeG Σ} {𝔄l 𝔅l} E L (tyl: typel 𝔄l) (tyl': typel 𝔅l)
  (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) (gl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔅l 𝔄l) : Prop :=
  HForall2_2flip (λ _ _ ty ty' f g, eqtype E L ty ty' f g) tyl tyl' fl gl.
```

**`struct_ty`** — the type of a struct (without an unsized tail) *(typing/struct.v:367)*
```coq
Notation struct_ty L tyl := (gstruct_ty L false tyl).
```

**`tstruct_ty`** — the type of a struct with an unsized tail *(typing/struct.v:368)*
```coq
Notation tstruct_ty L tyl := (gstruct_ty L true tyl).
```

**`own_slice`** — boxes of slices *(typing/slice.v:109)*
```coq
Notation own_slice ty := (own_ty 0 (slice_ty ty)).
```

**`int`** — the integer type `isize` *(typing/int.v:37)*
```coq
Notation int := (int_ty isize).
```

**`ghost_type`** — ghost types: ownership without bytes *(typing/type.v:1509)*
```coq
Record ghost_type `{!typeG Σ} 𝔄 := {
  gt_gho : ~~𝔄 → thread_id → iProp Σ;
  gt_const : ∀ (x : ~~𝔄) π1 π2 , @vπ 𝔄 x π1 = @vπ 𝔄 x π2;
  gt_non_prophetic (x: ~~𝔄) : @ξl 𝔄 x = [];
  (* A ghost value has no trait-object metadata. *)
  gt_novts (x: ~~𝔄) : syn_vtables x = [];
  (* As [ty_check]: a MiniRust value that agrees with the fancy value of a ghost value is
     valid. *)
  gt_check σ (x: ~~𝔄) fv v :
    syn_fval x = Some fv → fv_agree (syn_mty 𝔄) fv v → check_value σ (syn_mty 𝔄) v;
}.
```

**`pcell_pair_ty`** — the pair of a `PCell` and its permission *(typing/pcell.v:613)*
```coq
Definition pcell_pair_ty {𝔄} (ty: type 𝔄) :
    type (structₛ (pcell_pair_layout (syn_mty 𝔄))
      [pcellₛ (syn_wlm 𝔄); trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄)]) :=
  struct_ty (pcell_pair_layout (syn_mty 𝔄)) +[pcell_ty (syn_wlm 𝔄); cell_points_to_ty ty].
```

**`uniq_bor_thin_ptr`** — the location of the referent of a unique borrow *(typing/uniq_util.v:170)*
```coq
Definition uniq_bor_thin_ptr {𝔄} (m: ~~ (uniq_borₛ 𝔄)) : thin_ptr :=
    match m with (l, x0, ξi, d', g', idx) => l end.
```

**`uniq_bor_current`** — the current value of the referent of a unique borrow *(typing/uniq_util.v:173)*
```coq
Definition uniq_bor_current {𝔄} (m: ~~ (uniq_borₛ 𝔄)) : ~~ 𝔄 :=
    match m with (l, x0, ξi, d', g', idx) => x0 end.
```

**`uniq_bor_future`** — the prophesied final value of the referent of a unique borrow *(typing/uniq_util.v:176)*
```coq
Definition uniq_bor_future {𝔄} (m: ~~ (uniq_borₛ 𝔄)) (π : proph_asn) : 𝔄 := (vπ m π).2.
```

**`uniq_bor_ξi`** — the prophecy variable of a unique borrow *(typing/uniq_util.v:178)*
```coq
Definition uniq_bor_ξi {𝔄} (m: ~~ (uniq_borₛ 𝔄)) : positive :=
    match m with (l, x0, ξi, d', g', idx) => ξi end.
```

**`array_to_list`** — the list of the elements of an array *(typing/slice_ty.v:302)*
```coq
Definition array_to_list {𝔄 n} (xs: ~~(arrayₛ n 𝔄)) : list (~~𝔄) := vec_to_list (plist_to_vec xs).
```

**`parray_to_list`** — the list of the components of a `plist` over `replicate n X` *(typing/slice_ty.v:400)*
```coq
Definition parray_to_list {A} {F: A → Type} {X n} (xs: plist F (replicate n X)) : list (F X) :=
  vec_to_list (plist_to_vec xs).
```

#### Programs

**`GhostOp`** — a ghost operation: a no-op *(typing/ghost.v:10)*
```coq
Definition GhostOp : expr := (Skip ;; MkTuple [])%E.
```

**`GhostRet`** — the function of a ghost operation returning its argument *(typing/ghost.v:11)*
```coq
Definition GhostRet : val := (λ: ["p"], "p")%V.
```

**`delete`** — `delete [n; a; l]` frees the `n` bytes at `l` *(lang/lib/new_delete.v:14)*
```coq
Definition delete : val :=
  λ: ["n"; "a"; "thin_ptr"],
    if: "n" ≤ #0 then #☠
    else Free "n" "a" "thin_ptr".
```

**`spawn`** — Rust's `thread::spawn` *(typing/spawn.v:97)*
```coq
Definition spawn (m: mty) (call_once: val) : val :=
  fn: ["f"] :=
    let: "call_once" := call_once in
    let: "j" := (spawn m
      [λ: ["c"], letcall: "r" := "call_once" ["f"] in finish m ["c"; "r"]]) in
    return: ["j"].
```

#### Heterogeneous lists

**`hlist`** — heterogeneous lists *(util/fancy_lists.v:9)*
```coq
Inductive hlist {A} (F: A → Type) : list A → Type :=
| hnil: hlist F []
| hcons {X Xl} : F X → hlist F Xl → hlist F (X :: Xl).
```

**`plist`** — product lists (tuples over a list of indices) *(util/fancy_lists.v:157)*
```coq
Fixpoint plist (Xl: list A) : Type :=
  match Xl with [] => *[] | X :: Xl' => F X *:: plist Xl' end.
```

**`plistc`** — product lists of a constant type *(util/fancy_lists.v:386)*
```coq
Definition plistc {A} (B: Type) (Xl: list A) : Type := plist (const B) Xl.
```

**`plist2`** — product lists over two lists of indices *(util/fancy_lists.v:320)*
```coq
Fixpoint plist2 Xl Yl : Type :=
  match Xl, Yl with
  | [], [] => *[]
  | X :: Xl', Y :: Yl' => (F X Y) *:: (plist2 Xl' Yl')
  | _, _ => ∅
  end.
```

**`hmap`** — the map of a heterogeneous list *(util/fancy_lists.v:37)*
```coq
Fixpoint hmap {G} (f: ∀X, F X → G X) {Xl} (xl: hlist F Xl)
  : hlist G Xl :=
  match xl with +[] => +[] | x +:: xl' => f _ x +:: hmap f xl' end.
```

**`hzip_with`** — the zip of two heterogeneous lists *(util/fancy_lists.v:274)*
```coq
Fixpoint hzip_with {A} {F G H: A → Type} {Xl} (f: ∀X, F X → G X → H X)
  (xl: hlist F Xl) (yl: plist G Xl) : hlist H Xl :=
  match xl, yl with
  | +[], _ => +[]
  | x +:: xl', y -:: yl' => f _ x y +:: hzip_with f xl' yl'
  end.
```

**`hreplicate`** — a heterogeneous list of `n` copies *(util/fancy_lists.v:55)*
```coq
Fixpoint hreplicate {X} n (x: F X) : hlist F (replicate n X) :=
  match n with 0 => +[] | S m => x +:: hreplicate m x end.
```

**`preplicate`** — a product list of `n` copies *(util/fancy_lists.v:194)*
```coq
Fixpoint preplicate {X} n (x: F X) : plist (replicate n X) :=
  match n with 0 => -[] | S m => x -:: preplicate m x end.
```

**`psep`** — the split of a product list over `Xl ++ Yl` *(util/fancy_lists.v:218)*
```coq
Notation psep := (λ xl, (psepl xl, psepr xl)).
```

**`plast`** — the last component of a product list over `Xl ++ [X]` *(util/fancy_lists.v:223)*
```coq
Definition plast {A} {F: A → Type} {Xl X} (xl: plist F (Xl ++ [X])) : F X := phd (psepr xl).
```

**`pzip`** — the zip of two product lists into pairs *(util/fancy_lists.v:288)*
```coq
Notation pzip := (pzip_with (λ _, pair)).
```

**`pforall`** — a predicate holds at every component of a product list *(util/fancy_lists.v:540)*
```coq
Fixpoint pforall {Xl} (Φ: ∀X, F X → Prop) (xl: plist F Xl) : Prop :=
  match Xl, xl with [], _ => True | _::_, x -:: xl' => Φ _ x ∧ pforall Φ xl' end.
```

**`to_xsum`** — a sum over a list of indices as an index and its component *(util/fancy_lists.v:500)*
```coq
Fixpoint to_xsum {Xl} : psum F Xl → xsum Xl :=
  match Xl with
  | [] => absurd
  | _::_ => λ s, match s with
    | inl a => @xinj (_::_) 0%fin a
    | inr s' => let 'xinj j b := to_xsum s' in @xinj (_::_) (FS j) b
    end
  end.
```

**`pinj`** — the injection at `i` into a sum over a list of indices *(util/fancy_lists.v:433)*
```coq
Fixpoint pinj {Xl: list A} : ∀i, F (Xl !!ₗ i) → psum Xl :=
  match Xl with
  | [] => fin_0_inv _
  | X :: Xl' => fin_S_inv (λ i, F ((X :: Xl') !!ₗ i) → F X + psum Xl')
      inl (λ j x, inr (@pinj Xl' j x))
  end.
```

**`pnone`** — the product list of options with `None` everywhere *(prophecy/syn_type.v:121)*
```coq
Fixpoint pnone {A} {F : A → Type} (l : list A) : plist (λ a, option (F a)) l :=
  match l with [] => -[] | _ :: l => None -:: pnone l end.
```

**`ponly`** — the product list of options with `o` at `i` and `None` elsewhere *(prophecy/syn_type.v:127)*
```coq
Fixpoint ponly {A} {F : A → Type} {Xl : list A} : ∀ i, option (F (Xl !!ₗ i)) → plist (λ a, option (F a)) Xl :=
  match Xl return ∀ i : fin (length Xl), option (F (Xl !!ₗ i)) → plist (λ a, option (F a)) Xl with
  | [] => fin_0_inv _
  | X :: Xl' => fin_S_inv (λ i, option (F ((X :: Xl') !!ₗ i)) → option (F X) *:: plist (λ a, option (F a)) Xl')
      (λ o, o -:: pnone Xl') (λ j o, None -:: @ponly A F Xl' j o)
  end.
```

**`IntoPlistc`** — a list is the constant product list `yl` *(util/fancy_lists.v:411)*
```coq
Class IntoPlistc {A} {Xl: list A} {B} (xl: list B) (yl: plistc B Xl) :=
  into_plistc: xl = yl.
```

**`HForall_1`** — a relation holds between the elements of two heterogeneous lists *(util/fancy_lists.v:551)*
```coq
Inductive HForall_1 (Φ: ∀X, F X → G X → Prop)
  : ∀{Xl}, hlist F Xl → plist G Xl → Prop :=
| HForall_1_nil: HForall_1 Φ +[] -[]
| HForall_1_cons {X Xl} (x: _ X) y (xl: _ Xl) yl :
    Φ _ x y → HForall_1 Φ xl yl → HForall_1 Φ (x +:: xl) (y -:: yl).
```

**`plast_map`** — the last component of a product list changed by `f` *(typing/tstruct_ty.v:78)*
```coq
Definition plast_map {A} {F: A → Type} {Xl X Y} (f: F X → F Y) (xl: plist F (Xl ++ [X]))
    : plist F (Xl ++ [Y]) :=
  psnoc (psepl xl) (f (plast xl)).
```

**`hlist_set`** — replacing the element at `i` of a heterogeneous list *(typing/lstate.v:74)*
```coq
Fixpoint hlist_set {Xl} (xl: hlist F Xl) : ∀ i, F (Xl !!ₗ i) → hlist F Xl :=
  match xl in hlist _ Xl return ∀ i, F (Xl !!ₗ i) → hlist F Xl with
  | +[] => fin_0_inv _
  | @hcons _ _ X Xl' x xl' => fin_S_inv (λ i, F ((X :: Xl') !!ₗ i) → hlist F (X :: Xl'))
      (λ y, y +:: xl') (λ j y, x +:: hlist_set xl' j y)
  end.
```

## Place typing

Places are typed by place types `lty` (a syntax tree whose leaves are types, blocked types, moved-out types, …) inside a context `p ◁ₗ lt`. A place under focus is written `pctx_plug K lt`, where the place context `K : pctx` records the path from the root (fields, box derefs, enum variants, `&uniq`/`&shr` derefs). Each unified rule is stated once for every context `K` and is limited by the side conditions below.

### Place types and contexts

**`plen`** — the length of the left part of a split slice place (`ConcatLty`): a constant or a path *(typing/ltype.v:162)*
```coq
Inductive plen := ConstLength (n: nat) | VariableLength (p: path) | EndLength (k: nat).
```

**`px_len`** — the value of a `plen` (a path is evaluated purely, `eval_path`) *(typing/ltype.v:164)*
```coq
Definition px_len (px: plen) (n: nat) : nat :=
  match px with
  | ConstLength k => k
  | VariableLength p =>
      match eval_path p with Some (MLitV (VInt z)) => Z.to_nat z | _ => 0%nat end
  | EndLength k => if bool_decide (k ≤ n) then n - k else S n
  end.
```

**`px_ok`** — a path `plen` evaluates to a `usize` (the place owns `p ◁ᵥ usize`) *(typing/ltype.v:172)*
```coq
Definition px_ok (px: plen) : Prop :=
  match px with
  | ConstLength _ | EndLength _ => True
  | VariableLength p => ∃ z, eval_path p = Some (MLitV (VInt z)) ∧ int_in_range usize z
  end.
```

**`px_closed`** — the path of a `plen` is closed (required at every `ConcatLty` node of a well-formed place, `lty_wknode`) *(typing/ltype.v:180)*
```coq
Definition px_closed (px: plen) : Prop :=
  match px with
  | ConstLength _ | EndLength _ => True
  | VariableLength p => Closed [] p
  end.
```

**`pctx_pclosed`** — the paths of the slice steps of a place context are closed (`px_closed`) *(typing/lpath.v:4006)*
```coq
Fixpoint pctx_pclosed {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  match K with
  | PHole => True
  | PConcatL K _ px | PConcatR _ K px | PSliceAt _ px _ K => px_closed px ∧ pctx_pclosed K
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
  | PUniq _ K | PShr _ K | PResUniq _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K => pctx_pclosed K
  end.
```

**`lty`** — place types *(typing/ltype.v:413)*
```coq
Inductive lty : syn_type → Type :=
| OfTy {𝔄} (ty: type 𝔄) : lty 𝔄
| UniqBlocked {𝔄} (ty: type 𝔄) (κ: lft) : lty 𝔄
| UniqLty {𝔄} (lt: lty 𝔄) (κ: lft) : lty (uniq_borₛ 𝔄)
| OwnPtrLty {𝔄} (n: nat) (lt: lty 𝔄) : lty (boxₛ 𝔄)
(* A struct ([u = false]) or a struct whose last field is unsized ([u = true], its tail;
   [design_docs/layout-meta-and-slices.md], §13.4). *)
| GStructLty {𝔄l} (L: struct_layout) (u: bool) (lts: hlist lty 𝔄l)
    : lty (gstructₛ L u 𝔄l)
| ShrBlocked {𝔄} (lt: lty 𝔄) (κ: lft) : lty 𝔄
| SumLty {𝔄l} (EL: enum_layout) (tyl: typel 𝔄l) (i: fin (length 𝔄l))
    (lt: lty (𝔄l !!ₗ i))
    : lty (enumₛ EL 𝔄l)
| ShrLty {𝔄} (lt: lty 𝔄) (κ: lft) : lty (at_thin_ptrₛ 𝔄)
| OfRes {𝔄} (ty: type 𝔄) : lty 𝔄
| ResUniqLty {𝔄} (lt: lty 𝔄) (κ: lft) : lty (uniq_borₛ 𝔄)
| Moved {𝔄} (ty: type 𝔄) : lty 𝔄
(* Slice places ([design_docs/layout-meta-and-slices.md], §8;
   [design_docs/slice-unfold-design.md]): any number of elements, each of place type [lt]
   (folded elements: [SliceLty (OfTy ty)]); exactly [n] elements, each of place type [lt]; a
   slice split after [px_len px] elements; an array [[ty; n]] viewed as the slice place
   [lt]. *)
| SliceLty {𝔄} (lt: lty 𝔄) : lty (sliceₛ 𝔄)
| ArrayLty {𝔄} (n: nat) (lt: lty 𝔄) : lty (sliceₛ 𝔄)
| ConcatLty {𝔄} (l r: lty (sliceₛ 𝔄)) (px: plen) : lty (sliceₛ 𝔄)
| AsSliceLty {𝔄} (n: nat) `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) : lty (arrayₛ n 𝔄)
(* An unfolded union of layout [UL] ([design_docs/union-counting.md], §3): one optional
   child per field ([None] for an invalid field); [tyl] gives the types of the invalid
   fields in the folded type ([uftys]). Its bytes are in a counting storage, whose tokens
   the valid fields hold ([union_cnode]). *)
| UnionLty {𝔄l} (UL: union_layout) (tyl: typel 𝔄l)
    (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) : lty (unionₛ UL 𝔄l)
(* An opened subplace ([design_docs/opened-lty-nested-plan.md]) of folded type [ty] below a
   unique borrow: its contents [lt] (any place type, at an owned position for the lenders),
   with the open tokens of the keys [κl], which keep [κo] alive ([opened_node] takes [κo]
   and [κl] from the pattern [PatOpened κo κl _], [lty_pat] makes them agree). *)
| OpenedLty {𝔄} (lt: lty 𝔄) (ty: type 𝔄) (κo: lft) (κl: list (lft * list lft)) : lty 𝔄
(* A drop-blocked leaf ([design_docs/elaborated-drop.md], §3.1): the memory of a moved-out
   leaf [Moved ty] lent to a droppable borrow at [α] ([&uniq_droppable{α} ty]); its value and
   its byte state are those of the leaf before the borrow, and it becomes [Moved ty] once
   [α] has ended ([drop_blocked_bleaf]). *)
| DropBlocked {𝔄} (ty: type 𝔄) (α: lft) : lty 𝔄
(* A part of exactly [k] elements of a slice place, seen as the array place [lt] (of folded
   type [array_ty k ty]); [w] is a default array value (for the values of other
   lengths, which it does not own). *)
| AsArrayLty {𝔄} (k: nat) `{!ArrayLen k} (ty: type 𝔄) (w: ~~(arrayₛ k 𝔄))
    (lt: lty (arrayₛ k 𝔄)) : lty (sliceₛ 𝔄)
(* An enum of layout [EL] at the variant [j] of its value, whose payload has the place type
   [lts +!! j] ([sum_any_node]: the rest of the bytes of variant [j] and its payload; the
   place types of the other variants own nothing). Its folded type is computed from [lts].
   Only at owned positions ([lty_wfg]): it has no interpretation in [Uniq] mode nor in views,
   and its components have no opened nodes ([lty_otoks]). There is no context step into a
   component: a component is reached after a case on the variant
   ([design_docs/multi-variant-sum.md]). *)
| SumAnyLty {𝔄l} (EL: enum_layout) (lts: hlist lty 𝔄l) : lty (enumₛ EL 𝔄l)
(* A maybe-moved leaf ([design_docs/maybe-moved.md]): [OfTy ty] if the drop flag named [φ]
   is [true], [Moved ty] otherwise; it holds half of the token of [φ] (the flag element
   [f ◁ᵇ{φ, true} _] of [typing/drop_flag.v] holds the other half). Only at owned positions
   outside views and opened contents ([lty_wfg]), of a sized type. *)
| MaybeMoved {𝔄} (φ: dflag_id) (ty: type 𝔄) : lty 𝔄
(* A uniform slice place with one focused element ([design_docs/slice-unfold-design.md],
   §3.4): every element has the place type [lt] but the element [px_len px 0], which has
   [lt_x]; the element paths are those of [SliceLty lt]. *)
| SliceAtLty {𝔄} (lt: lty 𝔄) (px: plen) (lt_x: lty 𝔄) : lty (sliceₛ 𝔄).
```

`OfTy ty`: an owned leaf; `UniqBlocked ty κ`: lent out by `&uniq` until `κ` ends; `ShrBlocked lt κ`: the place `lt` shared until `κ` ends (a leaf `ShrBlocked (OfTy ty) κ`, or a compound place shared as a whole, `lty_shrin`); `Moved ty`: moved out (uninitialized); `OfRes ty`: a leaf under a resolved borrow; `OwnPtrLty`, `UniqLty`, `ShrLty`, `ResUniqLty`: unfolded box, `&uniq`, `&shr` and resolved `&uniq`; `StructLty`/`SumLty`: unfolded struct / enum at a known variant (`GStructLty L true`: a struct with an unsized tail, §13.4); `DropBlocked ty α`: a moved-out leaf whose memory is lent to a droppable borrow at `α` (`&uniq_droppable{α} ty`), `Moved ty` once `α` ends; `SumAnyLty EL lts`: an enum at the variant `j` of its value whose payload has the place type `lts +!! j` (a place type per variant, the join of paths that opened different variants; not below shared references, no context step into a component); `MaybeMoved φ ty`: `OfTy ty` if the drop flag named `φ` is set, `Moved ty` otherwise (owned positions outside views only, sized).

**`pctx`** — place contexts (paths into a place type); the owned step `GPOwn b n K` is the dereference of a box (`POwn n K`, `b = false`, checked) or the allocation of a local (`PLocal n K`, `b = true`, MiniRust's `Local`) *(typing/lpath.v:1071)*
```coq
Inductive pctx : syn_type → syn_type → Type :=
| PHole {𝔅} : pctx 𝔅 𝔅
(* The field [length 𝔄lb] of a struct, with the fields [lb] before it and [la] after it. *)
(* [u = true]: a struct whose last field is unsized ([gstructₛ L true]); its tail is the
   last field, [GPField L true lb K +[]] ([design_docs/layout-meta-and-slices.md], §13.4). *)
| GPField {𝔅 𝔄lb 𝔄 𝔄la} (L: struct_layout) (u: bool) (lb: hlist lty 𝔄lb)
    (K: pctx 𝔅 𝔄) (la: hlist lty 𝔄la) : pctx 𝔅 (gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))
(* The referent of an owned pointer of size [n]: a box ([b = false], [POwn n K]), or the
   allocation of a local ([b = true], [PLocal n K]: MiniRust's [Local], whose place is not
   checked for alignment, [pctx_place]). *)
| GPOwn {𝔅 𝔄'} (b: bool) (n: nat) (K: pctx 𝔅 𝔄') : pctx 𝔅 (boxₛ 𝔄')
(* The payload of a sum at variant [i]; [w] is a default value of the payload,
   used (by [pctx_get]) only for values of other variants. *)
| PSum {𝔅 𝔄l} (EL: enum_layout) (tyl: typel 𝔄l) (i: fin (length 𝔄l))
    (w: ~~ (𝔄l !!ₗ i))
    (K: pctx 𝔅 (𝔄l !!ₗ i)) : pctx 𝔅 (enumₛ EL 𝔄l)
(* The referent of a unique borrow at [κ] (a nested place, see [UniqLty]). *)
| PUniq {𝔅 𝔄'} (κ: lft) (K: pctx 𝔅 𝔄') : pctx 𝔅 (uniq_borₛ 𝔄')
(* The referent of a shared reference at [κ] (a read-only view, see [ShrLty]). *)
| PShr {𝔅 𝔄'} (κ: lft) (K: pctx 𝔅 𝔄') : pctx 𝔅 (at_thin_ptrₛ 𝔄')
(* The referent of a resolved unique borrow at [κ] (a read-only view, see
   [ResUniqLty]). *)
| PResUniq {𝔅 𝔄'} (κ: lft) (K: pctx 𝔅 𝔄') : pctx 𝔅 (uniq_borₛ 𝔄')
(* Slice places ([design_docs/layout-meta-and-slices.md], §8): the left part of a split
   slice (the first [px_len px] elements), the right part (the rest), the element of a
   slice of one element ([ArrayLty 1]; [w] is a default value of the element, used by
   [pctx_get] for slices of other lengths, which are not owned), and the slice place of an
   array. *)
| PConcatL {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) (r: lty (sliceₛ 𝔄)) (px: plen) : pctx 𝔅 (sliceₛ 𝔄)
| PConcatR {𝔅 𝔄} (l: lty (sliceₛ 𝔄)) (K: pctx 𝔅 (sliceₛ 𝔄)) (px: plen) : pctx 𝔅 (sliceₛ 𝔄)
| PElem {𝔅 𝔄} (w: ~~𝔄) (K: pctx 𝔅 𝔄) : pctx 𝔅 (sliceₛ 𝔄)
| PAsSlice {𝔅 𝔄} (n: nat) `{!ArrayLen n} (ty: type 𝔄) (K: pctx 𝔅 (sliceₛ 𝔄))
    : pctx 𝔅 (arrayₛ n 𝔄)
(* The field [i] of an unfolded union ([UnionLty], [design_docs/union-counting.md], §3.3)
   whose other fields [j] are invalid ([os +!! j = None]) or valid places
   ([os +!! j = Some lt]); the entry [os +!! i] is ignored. [w] is a default value of the
   field, used (by [pctx_get]) only for unions whose entry [i] is [None], which are not
   owned. *)
| PUnionF {𝔅 𝔄l} (UL: union_layout) (tyl: typel 𝔄l) (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)
    (i: fin (length 𝔄l)) (w: ~~ (𝔄l !!ₗ i)) (K: pctx 𝔅 (𝔄l !!ₗ i)) : pctx 𝔅 (unionₛ UL 𝔄l)
(* The contents of an opened node ([OpenedLty], [design_docs/opened-lty-nested-plan.md]) of
   folded type [ty]: transparent (the same value, path, location and kind). *)
| POpened {𝔅 𝔄} (ty: type 𝔄) (κo: lft) (κl: list (lft * list lft)) (K: pctx 𝔅 𝔄) : pctx 𝔅 𝔄
(* A part of [k] elements of a slice place seen as an array ([AsArrayLty]); [w] is a
   default array value, used by [pctx_get] for slices of other lengths, which are not
   owned. *)
| PAsArray {𝔅 𝔄} (k: nat) `{!ArrayLen k} (ty: type 𝔄) (w: ~~(arrayₛ k 𝔄))
    (K: pctx 𝔅 (arrayₛ k 𝔄)) : pctx 𝔅 (sliceₛ 𝔄)
(* The focused element [px_len px 0] of a slice place whose other elements are at [lt]
   ([SliceAtLty]); [w] is a default value of the element, used by [pctx_get] for slices
   without that element, which are not owned. *)
| PSliceAt {𝔅 𝔄} (lt: lty 𝔄) (px: plen) (w: ~~𝔄) (K: pctx 𝔅 𝔄) : pctx 𝔅 (sliceₛ 𝔄).
```

**`pctx_plug`** — plug a place type into a context *(typing/lpath.v:1132)*
```coq
Fixpoint pctx_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lty 𝔅 → lty 𝔄 :=
  match K in pctx 𝔅 𝔄 return lty 𝔅 → lty 𝔄 with
  | PHole => λ lt, lt
  | GPField L u lb K la => λ lt, GStructLty L u (lb h++ pctx_plug K lt +:: la)
  | GPOwn _ n K => λ lt, OwnPtrLty n (pctx_plug K lt)
  | @PSum _ _ EL tyl i _ K => λ lt, @SumLty _ _ _ EL tyl i (pctx_plug K lt)
  | PUniq κ K => λ lt, UniqLty (pctx_plug K lt) κ
  | PShr κ K => λ lt, ShrLty (pctx_plug K lt) κ
  | PResUniq κ K => λ lt, ResUniqLty (pctx_plug K lt) κ
  | PConcatL K r px => λ lt, ConcatLty (pctx_plug K lt) r px
  | PConcatR l K px => λ lt, ConcatLty l (pctx_plug K lt) px
  | PElem _ K => λ lt, ArrayLty 1 (pctx_plug K lt)
  | PAsSlice n ty K => λ lt, AsSliceLty n ty (pctx_plug K lt)
  | @PUnionF _ _ UL tyl os i _ K => λ lt, UnionLty UL tyl
      (hlist_set os i (Some (pctx_plug K lt)))
  | POpened ty κo κl K => λ lt, OpenedLty (pctx_plug K lt) ty κo κl
  | PAsArray k ty w K => λ lt, AsArrayLty k ty w (pctx_plug K lt)
  | PSliceAt lt0 px _ K => λ lt, SliceAtLty lt0 px (pctx_plug K lt)
  end.
```

**`pctx_get`** — the model of the focused part *(typing/lpath.v:1152)*
```coq
Fixpoint pctx_get {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → ~~𝔅 :=
  match K in pctx 𝔅 𝔄 return ~~𝔄 → ~~𝔅 with
  | PHole => λ x, x
  | GPField _ _ _ K _ => λ x, pctx_get K (phd (psepr x))
  | GPOwn _ _ K => λ x, pctx_get K x.2
  | PSum _ _ i w K => λ x, pctx_get K (psum_proj_or i x w)
  | PUniq _ K => λ x, pctx_get K (uniq_bor_current x)
  | PShr _ K => λ x, pctx_get K x.2
  | PResUniq _ K => λ x, pctx_get K (uniq_bor_current x)
  | PConcatL K _ px => λ xs, pctx_get K (take (px_len px (length xs)) xs)
  | PConcatR _ K px => λ xs, pctx_get K (drop (px_len px (length xs)) xs)
  | PElem w K => λ xs, pctx_get K (hd w xs)
  | PAsSlice _ _ K => λ xs, pctx_get K (array_to_list xs)
  | PUnionF _ _ _ i w K => λ x, pctx_get K (union_get i x w)
  | POpened _ _ _ K => pctx_get K
  | PAsArray k _ w K => λ xs, pctx_get K (parray_set k w xs)
  | PSliceAt _ px w K => λ xs, pctx_get K (nth (px_len px 0) xs w)
  end.
```

**`pctx_in_region`** — the hole is in the byte region of the root of `K`: no pointer step between them *(typing/lpath.v:1596)*
```coq
Fixpoint pctx_in_region {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => false
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PConcatL K _ _ | PConcatR _ K _
  | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_in_region K
  end.
```

**`pctx_hole_offset`** — the byte offset of the hole in the region of the root of `K`, for a place of value `x` *(typing/lpath.v:1606)*
```coq
Fixpoint pctx_hole_offset {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → nat :=
  match K in pctx 𝔅 𝔄 return ~~𝔄 → nat with
  | PHole => λ _, 0%nat
  | @GPField _ 𝔄lb 𝔄 𝔄la L u _ K _ => λ x,
      (struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb) + pctx_hole_offset K (phd (psepr x)))%nat
  | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => λ _, 0%nat
  | @PSum _ 𝔄l EL _ i w K => λ x, (enum_offset EL 𝔄l i + pctx_hole_offset K (psum_proj_or i x w))%nat
  | @PUnionF _ 𝔄l UL _ _ i w K => λ x, (union_offset UL 𝔄l i + pctx_hole_offset K (union_get i x w))%nat
  | POpened _ _ _ K => pctx_hole_offset K
  | PConcatL K _ px => λ xs, pctx_hole_offset K (take (px_len px (length xs)) xs)
  | @PConcatR _ 𝔄' _ K px => λ xs,
      (px_len px (length xs) * syn_bsize 𝔄' + pctx_hole_offset K (drop (px_len px (length xs)) xs))%nat
  | PElem w K => λ xs, pctx_hole_offset K (hd w xs)
  | PAsSlice _ _ K => λ xs, pctx_hole_offset K (array_to_list xs)
  | PAsArray k _ w K => λ xs, pctx_hole_offset K (parray_set k w xs)
  | @PSliceAt _ 𝔄' _ px w K => λ xs,
      (px_len px 0 * syn_bsize 𝔄' + pctx_hole_offset K (nth (px_len px 0) xs w))%nat
  end.
```

**`pctx_bset`** — the bytes at an offset of the hole written into the box and the unions above the hole, up to the nearest pointer above it (the values are unchanged) *(typing/lpath.v:1628)*
```coq
Fixpoint pctx_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → nat → list fbyte → ~~𝔄 :=
  match K in pctx 𝔅 𝔄 return ~~𝔄 → nat → list fbyte → ~~𝔄 with
  | PHole => λ x _ _, x
  | @GPField _ 𝔄lb 𝔄 𝔄la _ _ _ K _ => λ x o fb,
      papp (Xl:=𝔄lb) (Yl:=𝔄 :: 𝔄la) (psepl x) (pctx_bset K (phd (psepr x)) o fb -:: ptl (psepr x))
  | GPOwn _ _ K => λ x o fb,
      ((x.1.1, if pctx_in_region K then list_inserts (pctx_hole_offset K x.2 + o) fb x.1.2 else x.1.2),
       pctx_bset K x.2 o fb)
  | PSum _ _ i _ K => λ x o fb,
      match psum_proj i x with Some y => pinj i (pctx_bset K y o fb) | None => x end
  | @PUnionF _ 𝔄l UL _ _ i _ K => λ x o fb,
      match x.2 -!! i with
      | Some y =>
          (if pctx_in_region K then
             union_merge_at (union_chs UL 𝔄l) x.1 (union_offset UL 𝔄l i + pctx_hole_offset K y + o) fb
           else x.1, pset x.2 i (Some (pctx_bset K y o fb)))
      | None => x
      end
  | PUniq _ K | PResUniq _ K => λ x o fb,
      uniq_bor_set_current x (pctx_bset K (uniq_bor_current x) o fb)
  | PShr _ _ => λ x _ _, x
  | PConcatL K _ px => λ xs o fb, pctx_bset K (take (px_len px (length xs)) xs) o fb ++ drop (px_len px (length xs)) xs
  | PConcatR _ K px => λ xs o fb, take (px_len px (length xs)) xs ++ pctx_bset K (drop (px_len px (length xs)) xs) o fb
  | PElem _ K => λ xs o fb, match xs with [] => [] | x :: xs' => pctx_bset K x o fb :: xs' end
  | PAsSlice n _ K => λ xs o fb, parray_set n xs (pctx_bset K (array_to_list xs) o fb)
  | POpened _ _ _ K => pctx_bset K
  | PAsArray k _ w K => λ xs o fb,
      if decide (length xs = k) then array_to_list (pctx_bset K (parray_set k w xs) o fb) else xs
  | PSliceAt _ px w K => λ xs o fb, <[px_len px 0 := pctx_bset K (nth (px_len px 0) xs w) o fb]> xs
  end.
```

**`pctx_bget`** — the bytes of the hole (of size `n`) recorded in the nearest box above it, if the hole is in the region of a box *(typing/lpath.v:1661)*
```coq
Fixpoint pctx_bget {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : ~~𝔄 → option (list fbyte) :=
  match K in pctx 𝔅 𝔄 return ~~𝔄 → option (list fbyte) with
  | PHole => λ _, None
  | GPField _ _ _ K _ => λ x, pctx_bget K n (phd (psepr x))
  | GPOwn _ _ K => λ x,
      if pctx_in_region K then Some (list_slice (pctx_hole_offset K x.2) n x.1.2) else pctx_bget K n x.2
  | PSum _ _ i w K => λ x, pctx_bget K n (psum_proj_or i x w)
  | PUnionF _ _ _ i w K => λ x, pctx_bget K n (union_get i x w)
  | PUniq _ K | PResUniq _ K => λ x, pctx_bget K n (uniq_bor_current x)
  | PShr _ _ => λ _, None
  | PConcatL K _ px => λ xs, pctx_bget K n (take (px_len px (length xs)) xs)
  | PConcatR _ K px => λ xs, pctx_bget K n (drop (px_len px (length xs)) xs)
  | PElem w K => λ xs, pctx_bget K n (hd w xs)
  | PAsSlice _ _ K => λ xs, pctx_bget K n (array_to_list xs)
  | POpened _ _ _ K => pctx_bget K n
  | PAsArray k _ w K => λ xs, pctx_bget K n (parray_set k w xs)
  | PSliceAt _ px w K => λ xs, pctx_bget K n (nth (px_len px 0) xs w)
  end.
```

**`pctx_wset`** — a write of the value `y` with the bytes `fb` at the hole: `pctx_set`, then `pctx_bset` at offset 0 *(typing/lpath.v:1681)*
```coq
Definition pctx_wset {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (y: ~~𝔅) (fb: list fbyte) : ~~𝔄 :=
  pctx_bset K (pctx_set K x y) 0 fb.
```

**notation `"p ◁ₗ lt"`** — a place `p` of place type `lt` (rooted at a value: box, `&uniq`, `&shr`) *(typing/vplace.v:142)*
```coq
Notation "p ◁ₗ lt" := (TCtx_sem _ p (vplace_own lt))
  (at level 55, format "p  ◁ₗ  lt").
```

**notation `"p ◁ₗown{ n } lt"`** — an owned place (a box) of place type `lt` *(typing/vplace.v:144)*
```coq
Notation "p ◁ₗown{ n } lt" := (TCtx_sem _ p (vplace_own (OwnPtrLty n lt)))
  (at level 55, format "p  ◁ₗown{ n }  lt").
```

**notation `"p ◁ₗ{ κ } lt"`** — a unique borrow whose contents have place type `lt` *(typing/vplace.v:146)*
```coq
Notation "p ◁ₗ{ κ } lt" := (TCtx_sem _ p (vplace_own (UniqLty lt κ)))
  (at level 55, format "p  ◁ₗ{ κ }  lt").
```

### Place expressions of contexts

The program of a place rule: the place expression of the hole of its context (`pctx_place`; the syntax and the evaluation of place expressions are in [Place expressions](#place-expressions)), its address (`pctx_vexpr`, `pctx_expr`) and the pointer to it (`pctx_vptr`).

**`pctx_vexpr`** — the address expression of the focused place *(typing/lpath.v:5609)*
```coq
Definition pctx_vexpr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_addr (pctx_place K (PEVal e)).
```

**`pctx_expr`** — the address expression of the hole below the address `e` of the root (`PEAt e`) *(typing/lpath.v:4290)*
```coq
Definition pctx_expr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := …
```

**`pctx_place`** — the place expression (`place_expr`, see [Place expressions](#place-expressions)) of the hole of a context; each step has the metadata kind of its own referent *(typing/lpath.v:3978)*
```coq
Fixpoint pctx_place {𝔅 𝔄} (K: pctx 𝔅 𝔄) (r: place_expr) : place_expr :=
  match K with
  | PHole => r
  | @GPField _ 𝔄lb 𝔄 𝔄la L u _ K la =>
      pctx_place K (if u && hnilb la && bool_decide (syn_kind 𝔄 = MKVtable)
        then PETail (sl_size (struct_hlay L (syn_mty <$> 𝔄lb))) (lm_strategy (syn_meta 𝔄)) r
        else PEField (struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) PMThin (length 𝔄lb))
          (if u && hnilb la then syn_kind 𝔄 else MKThin) r)
  | @PSum _ 𝔄l EL _ i _ K => pctx_place K (PEField (enum_offset EL 𝔄l i) MKThin (PEDowncast i r))
  | @PUnionF _ 𝔄l UL _ _ i _ K => pctx_place K (PEField (union_offset UL 𝔄l i) MKThin r)
  | POpened _ _ _ K => pctx_place K r
  | @GPOwn _ 𝔄' b _ K =>
      pctx_place K (PEDeref (syn_kind 𝔄') (if b then None else Some (lm_strategy (syn_meta 𝔄'))) r)
  | @PUniq _ 𝔄' _ K | @PShr _ 𝔄' _ K | @PResUniq _ 𝔄' _ K => pctx_place K (PEPtr 𝔄' r)
  | PConcatL K _ px => pctx_place K (PESubL px r)
  | @PConcatR _ 𝔄' _ K px => pctx_place K (PESubR px (syn_bsize 𝔄') r)
  | PElem _ K => pctx_place K (PEElem r)
  | PAsSlice n _ K => pctx_place K (PEUnsize n r)
  | PAsArray _ _ _ K => pctx_place K (PEAsArray r)
  | @PSliceAt _ 𝔄' _ px _ K => pctx_place K (PEIndex px (syn_bsize 𝔄') r)
  end.
```

**`pctx_vptr`** — the program of a borrow or a share: the pointer to the hole from the root pointer (MiniRust's `place.ptr`, `AddrOf`): thin for a sized hole (`pctx_vptr_sized`: its address `pctx_vexpr`), fat for a hole of kind `MKLen`: the root itself, the pointer loaded from its cell, or the address of the hole with the metadata of the root or of the loaded pointer (`widen`, the pointer evaluated once) *(typing/lpath.v:5610)*
```coq
Definition pctx_vptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e: expr) : expr := pe_ptr (pctx_place K (PEVal e)).
```

**`proj_place`** — the place expression of a projection: the hole of `K'` below the hole of `K`, in the place rooted at the value `p` (`pctx_place (pctx_app K K') (PEVal p)`); `pe_addr_proj_place`, `pe_ptr_proj_place`: its address and pointer are `pctx_vexpr`/`pctx_vptr` at `pctx_app K K'` *(typing/lpath.v:5824)*
```coq
Definition proj_place {ℭ 𝔅 𝔄} (K: pctx 𝔅 𝔄) (K': pctx ℭ 𝔅) (p: expr) : place_expr :=
  pctx_place (pctx_app K K') (PEVal p).
```

### Side conditions

Definitions of the side conditions of the place rules below.

**`pctx_lft`** — the lifetime that must be alive to access the focus (through `&uniq`s and `&shr`s): `pctx_lft'` from `static`; `static` on an owned path *(typing/pctx_acc.v:297)*
```coq
Definition pctx_lft {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lft :=
  pctx_lft' K static.
```

**`pctx_fopen`** — the lifetime kept alive by the first opened node on the path (the `&uniq`s above it need not be alive) *(typing/pctx_acc.v:328)*
```coq
Fixpoint pctx_fopen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : option lft :=
  match K with
  | PHole => None
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K => pctx_fopen K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | PAsArray _ _ _ K => pctx_fopen K
  | POpened _ κo _ _ => Some κo
  | PShr _ _ | PResUniq _ _ => None
  end.
```

**`pctx_blft`** — the lifetime under which the focus is borrowed/blocked *(typing/pctx_acc.v:316)*
```coq
Fixpoint pctx_blft {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lft :=
  match K with
  | PHole => static
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_blft K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K => pctx_blft K
  | PUniq κ K => match pctx_vlft K with Some β => β | None => κ ⊓ pctx_blft K end
  | PShr κ K | PResUniq κ K => pctx_slft K κ
  end.
```

**`pctx_slft`** — the lifetime of a shared reference to the focus *(typing/pctx_acc.v:265)*
```coq
Fixpoint pctx_slft {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κ: lft) : lft :=
  match K with
  | PHole => κ
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_slft K κ
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K => pctx_slft K κ
  | PUniq κ' K | PResUniq κ' K => pctx_slft K (κ ⊓ κ')
  | PShr κ' K => pctx_slft K κ'
  end.
```

**`lty_blk_ok`** — the blocked lifetimes of a new place type `lt'` at the focus (replacing `lt`): each was blocked in `lt` (and kept alive by an opened node there if it is in `lt'`), or is included in `pctx_blft K`; `lty_blk_ok_nil` (no blocked lifetimes), `lty_blk_ok_same`, `lty_blk_ok_incl` *(typing/place_puniq.v:82)*
```coq
Definition lty_blk_ok (E: elctx) (L: llctx) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) : Prop :=
  Forall (λ α, (α ∈ pat_blk_lfts (lty_pat lt) ∧
                 (α ∈ pat_okeys (lty_pat lt') → α ∈ pat_okeys (lty_pat lt))) ∨
               lctx_lft_incl E L α (pctx_blft K))
    (pat_blk_lfts (lty_pat lt')).
```

**`pctx_lft'`** — the lifetime that must be alive to access the focus, below lifetimes `κ` that must be alive above: each `&uniq`, `&shr` and resolved `&uniq` on the path adds its lifetime, an opened node drops the lifetimes above it (its outer tokens keep them alive); no lifetime of a type *(typing/pctx_acc.v:285)*
```coq
Fixpoint pctx_lft' {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κ: lft) : lft :=
  match K with
  | PHole => κ
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K
  | PAsArray _ _ _ K => pctx_lft' K κ
  | POpened _ _ _ K => pctx_lft' K static
  | PUniq κ' K | PShr κ' K | PResUniq κ' K => pctx_lft' K (κ ⊓ κ')
  end.
```

**`pctx_rleaf`** — the focus is a readable leaf (a resolved leaf only in the owned part of the place, from `lty_wf`) *(typing/place_read.v:63)*
```coq
Fixpoint pctx_rleaf {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lty 𝔅 → type 𝔅 → lft → Prop :=
  match K in pctx 𝔅 𝔄 return lty 𝔅 → type 𝔅 → lft → Prop with
  | PHole => lty_rleaf
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K
  | POpened _ _ _ K => pctx_rleaf K
  | PResUniq _ K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_rleaf K
  | PShr _ _ => λ lt ty κs, ty = lty_fold lt ∧ κs = static
  end.
```

**`lty_rleaf`** — the readable leaves; also a compound place as a whole (`lty_rleaf_comp`, at its folded type, while `lty_rlft` is alive) *(typing/place_res_ops.v:3188)*
```coq
Inductive lty_rleaf {ℭ} : lty ℭ → type ℭ → lft → Prop :=
| lty_rleaf_ofty ty : lty_rleaf (OfTy ty) ty static
| lty_rleaf_shrblk lt β : lty_shrin lt → lty_rleaf (ShrBlocked lt β) (lty_fold lt) β
| lty_rleaf_res ty : ResOwn ty → lty_rleaf (OfRes ty) ty static
| lty_rleaf_comp lt : lty_compb lt = true → lty_crleaf ℭ lt →
    lty_rleaf lt (lty_fold lt) (lty_rlft lt).
```

**`lty_crleaf`** — a compound place readable as a whole (structs without a tail, the slice place of an array with its array and split-slice nodes `slty_crleaf`, unfolded unions of `Copy` field types (`ultys_crleaf`), unblocked and shared-blocked leaves of `Copy` types) *(typing/place_res_ops.v:3099)*
```coq
Inductive lty_crleaf : ∀ 𝔄, lty 𝔄 → Prop :=
| crleaf_ofty {𝔄} (ty: type 𝔄) : Copy ty → lty_crleaf 𝔄 (OfTy ty)
| crleaf_shrblk {𝔄} (lt: lty 𝔄) β :
    Copy (lty_fold lt) → lty_shrin lt → lty_crleaf 𝔄 (ShrBlocked lt β)
| crleaf_struct {𝔄l} (Ly: struct_layout) (lts: hlist lty 𝔄l) :
    ltys_crleaf 𝔄l lts → lty_crleaf _ (GStructLty Ly false lts)
| crleaf_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) :
    Copy ty → lty_fold lt = slice_ty ty → slty_crleaf _ lt →
    lty_crleaf _ (AsSliceLty n ty lt)
| crleaf_union {𝔄l} (UL: union_layout) (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
    ListCopy tyl → ultys_crleaf 𝔄l lts → lty_crleaf _ (UnionLty UL tyl lts)
with ltys_crleaf : ∀ 𝔄l, hlist lty 𝔄l → Prop :=
| crleafs_nil : ltys_crleaf [] +[]
| crleafs_cons {𝔄 𝔄l} (lt: lty 𝔄) (lts: hlist lty 𝔄l) :
    lty_crleaf 𝔄 lt → ltys_crleaf 𝔄l lts → ltys_crleaf (𝔄 :: 𝔄l) (lt +:: lts)
with slty_crleaf : ∀ 𝔄, lty 𝔄 → Prop :=
| scrleaf_array {𝔄} n (lt: lty 𝔄) : lty_crleaf 𝔄 lt → slty_crleaf _ (ArrayLty n lt)
| scrleaf_concat {𝔄} (l r: lty (sliceₛ 𝔄)) px :
    lty_fold r = lty_fold l → slty_crleaf _ l → slty_crleaf _ r →
    slty_crleaf _ (ConcatLty l r px)
with ultys_crleaf : ∀ 𝔄l, hlist (λ 𝔅, option (lty 𝔅)) 𝔄l → Prop :=
| ucrleafs_nil : ultys_crleaf [] +[]
| ucrleafs_none {𝔄 𝔄l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
    ultys_crleaf 𝔄l lts → ultys_crleaf (𝔄 :: 𝔄l) (None +:: lts)
| ucrleafs_some {𝔄 𝔄l} (lt: lty 𝔄) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
    lty_crleaf 𝔄 lt → ultys_crleaf 𝔄l lts →
    ultys_crleaf (𝔄 :: 𝔄l) (Some lt +:: lts).
```

**`lty_rlft`** — the lifetime of a compound read or share in a view: those of its shared-blocked leaves (also through unfolded boxes and enums at a variant; for an unfolded union, those of its valid fields) *(typing/place_res_ops.v:3166)*
```coq
Fixpoint lty_rlft {𝔄} (lt: lty 𝔄) : lft :=
  match lt with
  | ShrBlocked _ β => β
  | GStructLty _ _ lts => foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_rlft lt) lts)
  | OwnPtrLty _ lt | SumLty _ _ _ lt | SliceLty lt | ArrayLty _ lt | AsSliceLty _ _ lt => lty_rlft lt
  | ConcatLty l r _ => lty_rlft l ⊓ lty_rlft r
  | UnionLty _ _ lts => foldr (λ κ κ', κ ⊓ κ') static
      (hcmap (λ _ ol, match ol with Some lt => lty_rlft lt | None => static end) lts)
  | _ => static
  end.
```

**`lty_compb`** *(typing/place_res_ops.v:3084)*
```coq
Definition lty_compb {𝔄} (lt: lty 𝔄) : bool :=
  match lt with
  | GStructLty _ _ _ | AsSliceLty _ _ _ | UnionLty _ _ _ => true
  (* A shared-blocked compound place is read from its shared view, at its node. *)
  | ShrBlocked lt' _ => negb (lty_ofty lt')
  | _ => false
  end.
```

**`lty_wf`** — the well-formedness of a place type, carried by `p ◁ₗ lt` (see `design_docs/rule-simplification.md`) *(typing/lty_wf.v:487)*
```coq
Definition lty_wf {𝔄} (lt: lty 𝔄) : Prop := lty_wfg wpos_top lt.
```

**`lty_wfg`** — well-formedness at a position: local checks per node (the fold-back shapes `lty_uknode` below `&uniq` and in resolved referents, slice place types at slice parts, sized elements and nested pointees) *(typing/lty_wf.v:430)*
```coq
Fixpoint lty_wfg (s: wpos) {𝔄} (lt: lty 𝔄) {struct lt} : Prop :=
  (if wp_part s then lty_snode lt else True) ∧
  (if wp_res s then Sized 𝔄 ∨ lty_leafb lt = true else True) ∧
  lty_wknode s lt ∧
  match lt with
  | OfTy _ | UniqBlocked _ _ | OfRes _ | Moved _ | DropBlocked _ _ => True
  (* The contents of a shared-blocked place ([lty_shrin]): sized, not at a fat position, or
     of [lty_ushapeb] (a slice place of sized elements, or a struct with such a tail) at the
     position of the node. *)
  | @ShrBlocked _ _ 𝔅 lt' _ =>
      (lty_shrinb true lt' ∧
        (lty_ofty lt' = false → (syn_sized 𝔅 ∨ lty_ushapeb lt' = true ∧ wp_res s = false ∧
          ∀ ℭ, 𝔅 = sliceₛ ℭ → syn_sized ℭ) ∧ lty_is_cpd lt')) ∧
      lty_wfg (wpos_blk s (if lty_ushapeb lt' then wp_uk s else uk_in (wp_uk s))) lt'
  | UniqLty lt' _ => lty_wfg (wpos_uniq s) lt'
  (* The pointee of a box is at a fat position ([own_node]): it may be unsized. *)
  | OwnPtrLty _ lt' => lty_wfg (wpos_own s) lt'
  (* The fields of a struct are sized but the unsized tail; a struct at the root is sized. *)
  | @GStructLty _ _ 𝔄l L u lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
      match lts with
      | +[] => True
      | lt' +:: lts' => lty_wfg (wpos_field s u (hnilb lts')) lt' ∧ go lts'
      end) _ lts ∧ Forall Sized (if u then removelast 𝔄l else 𝔄l) ∧
      (wp_root s = true → Sized (gstructₛ L u 𝔄l))
  (* The payloads of enums and the fields of unions are sized. *)
  | @SumLty _ _ 𝔅l _ _ i lt' => Sized (𝔅l !!ₗ i) ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt'
  | UnionLty _ _ lts =>
      foldr and True (hcmap (λ 𝔅 ol, match ol with
      | Some lt' => Sized 𝔅 ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt' | None => True end) lts)
  | ShrLty lt' _ => lty_wfg wpos_shr lt'
  | ResUniqLty lt' _ => lty_wfg (wpos_res s) lt'
  (* The elements of a uniform slice place: sized, of the constructors of [lty_colok]. *)
  | @SliceLty _ _ 𝔄' lt' => Sized 𝔄' ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt' ∧
      lty_colok false lt' = true
  (* The focused element at the position of an element. *)
  | @SliceAtLty _ _ 𝔄' lt' _ lt_x => Sized 𝔄' ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt' ∧
      lty_colok false lt' = true ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt_x
  | @ArrayLty _ _ 𝔄' _ lt' => Sized 𝔄' ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt'
  | @ConcatLty _ _ 𝔄' l r _ => Sized 𝔄' ∧ lty_wfg (wpos_slice s) l ∧ lty_wfg (wpos_slice s) r
  | @AsSliceLty _ _ 𝔄' _ _ _ lt' => Sized 𝔄' ∧ lty_wfg (wpos_slice s) lt'
  (* A nonempty part seen as an array; the array is at a position that is not fat. *)
  | @AsArrayLty _ _ 𝔄' k _ _ _ lt' => 0 < k ∧ Sized 𝔄' ∧
      lty_wfg (wpos_child s (uk_in (wp_uk s))) lt'
  (* An opened node only strictly inside the referent of a unique borrow, not in a view, nor
     in the contents of another opened node ([design_docs/opened-lty-nested-plan.md]). *)
  | OpenedLty lt' _ _ _ => wp_uk s ≠ UNone ∧ wp_view s = false ∧ wp_op s = false ∧
      lty_wfg (wpos_open s) lt'
  (* An enum at any variant: only at owned positions ([lty_wknode]) outside views; its
     components are sized, at the position of a payload, and have no opened nodes. *)
  | SumAnyLty _ lts => wp_view s = false ∧
      foldr and True (hcmap (λ 𝔅 lt, Sized 𝔅 ∧ lty_wfg (wpos_child s (uk_in (wp_uk s))) lt ∧ lty_no_open lt) lts)
  (* A maybe-moved leaf: of a sized type, only at owned positions ([lty_wknode]) outside
     views. *)
  | @MaybeMoved _ _ 𝔄' _ _ => Sized 𝔄' ∧ wp_view s = false
  end.
```

**`lty_colok`** — the place types of the elements of a uniform slice place (`SliceLty lt`, `ArrayLty n lt`): no opened, moved-out, drop-blocked or maybe-moved nodes, no sums at a variant; slice places and structs with a tail only below a box *(typing/lty_wf.v:365)*
```coq
Fixpoint lty_colok (b: bool) {𝔄} (lt: lty 𝔄) : bool :=
  match lt with
  | OfTy _ | UniqBlocked _ _ | ShrLty _ _ | OfRes _ | ResUniqLty _ _ => true
  | ShrBlocked lt' _ => lty_colok b lt'
  | UniqLty lt' _ => lty_colok false lt'
  | OwnPtrLty _ lt' => lty_colok true lt'
  | GStructLty _ u lts =>
      (b || negb u) && forallb id (hcmap (λ _ lt, lty_colok b lt) lts)
  | UnionLty _ _ lts =>
      forallb id (hcmap (λ _ ol, match ol with Some lt => lty_colok false lt | None => true end) lts)
  | SumAnyLty _ lts =>
      forallb id (hcmap (λ _ lt, lty_colok false lt) lts) &&
        bool_decide
          (length (filter (λ b: bool, b = true) (hcmap (λ _ lt, lty_has_ublk lt) lts)) ≤ 1)
  | SliceLty lt' | ArrayLty _ lt' => b && lty_colok false lt'
  | AsSliceLty _ _ lt' | AsArrayLty _ _ _ lt' => b && lty_colok true lt'
  | ConcatLty lt1 lt2 _ => b && lty_colok true lt1 && lty_colok true lt2
  | _ => false
  end.
```

**`lty_has_ublk`** — the place has unique-blocked leaves (at most one variant of an enum at any variant in an element has them, `lty_colok`) *(typing/lty_wf.v:346)*
```coq
Fixpoint lty_has_ublk {𝔄} (lt: lty 𝔄) : bool :=
  match lt with
  | UniqBlocked _ _ => true
  | ShrBlocked lt' _ | UniqLty lt' _ | OwnPtrLty _ lt' | SumLty _ _ _ lt' | SliceLty lt'
  | ArrayLty _ lt' | AsSliceLty _ _ lt' | AsArrayLty _ _ _ lt' | OpenedLty lt' _ _ _ =>
      lty_has_ublk lt'
  | ConcatLty lt1 lt2 _ | SliceAtLty lt1 _ lt2 => lty_has_ublk lt1 || lty_has_ublk lt2
  | GStructLty _ _ lts | SumAnyLty _ lts => existsb id (hcmap (λ _ lt, lty_has_ublk lt) lts)
  | UnionLty _ _ lts =>
      existsb id (hcmap (λ _ ol, match ol with Some lt => lty_has_ublk lt | None => false end) lts)
  | _ => false
  end.
```

**`ukind`** — the kinds of positions below unique borrows (inside a referent, at the fat root of a referent, at the tail of a struct there, at a part of a slice place) *(typing/ltype.v:6277)*
```coq
Inductive ukind := UNone | UIn | URoot | UTail | UESl.
```

**`lty_uknode`** — the node shapes at the kinds of positions below unique borrows *(typing/ltype.v:6300)*
```coq
Definition lty_uknode (k: ukind) {𝔄} (lt: lty 𝔄) : Prop :=
  match k with
  | UNone => True
  | UIn => match lt with
      | OfTy _ | UniqBlocked _ _ | ShrBlocked _ _ | ShrLty _ _ | OwnPtrLty _ _ | SumLty _ _ _ _
      | UniqLty _ _ => True
      | GStructLty _ u _ => u = false
      (* The elements are sized, as in [lty_wf]. *)
      | @AsSliceLty _ _ 𝔅 _ _ ty lt' => lty_fold lt' = slice_ty ty ∧ syn_sized 𝔅
      (* A union is foldable for a lender when its valid fields are ([lty_uok]). *)
      | UnionLty _ _ _ => True
      (* An opened node is never folded by a lender (its fold-back is vacuous). *)
      | OpenedLty _ _ _ _ => True
      | SumAnyLty _ _ => True
      | _ => False
      end
  | URoot => match lt with
      | OfTy _ | UniqBlocked _ _ | ShrBlocked _ _ | ShrLty _ _ | OwnPtrLty _ _ | SumLty _ _ _ _
      | UniqLty _ _ => True
      | SliceLty _ | ArrayLty _ _ => lty_esized lt
      | SliceAtLty lt' _ lt_x => lty_esized lt ∧ lty_fold lt_x = lty_fold lt'
      | GStructLty _ u lts => if u then hnilb lts = false else True
      | @AsSliceLty _ _ 𝔅 _ _ ty lt' => lty_fold lt' = slice_ty ty ∧ syn_sized 𝔅
      | ConcatLty l r _ => lty_esized lt ∧ lty_fold l = lty_fold r
      | @AsArrayLty _ _ 𝔅 k _ ty _ lt' => lty_fold lt' = array_ty k ty ∧ syn_sized 𝔅
      | UnionLty _ _ _ => True
      | OpenedLty _ _ _ _ => True
      | SumAnyLty _ _ => True
      | _ => False
      end
  | UTail => match lt with
      | OfTy _ | UniqBlocked _ _ | ShrBlocked _ _ | SliceLty _ | ArrayLty _ _ => lty_esized lt
      | ConcatLty l r _ | SliceAtLty l _ r => lty_esized lt ∧ lty_fold l = lty_fold r
      | @AsArrayLty _ _ 𝔅 k _ ty _ lt' => lty_fold lt' = array_ty k ty ∧ syn_sized 𝔅
      | _ => False
      end
  | UESl => match lt with
      | SliceLty _ | ArrayLty _ _ => True
      | ConcatLty l r _ | SliceAtLty l _ r => lty_fold l = lty_fold r
      (* A part seen as an array of sized elements. *)
      | @AsArrayLty _ _ 𝔅 k _ ty _ lt' => lty_fold lt' = array_ty k ty ∧ syn_sized 𝔅
      | _ => False
      end
  end.
```

**`lty_uok`** — foldable for a lender at a position: the node shapes, the referent of a nested `&uniq` at a fat root, slice places at any depth *(typing/ltype.v:6362)*
```coq
Fixpoint lty_uok (k: ukind) {𝔄} (lt: lty 𝔄) {struct lt} : Prop :=
  lty_uknode k lt ∧
  match lt with
  | OfTy _ | UniqBlocked _ _ | OfRes _ | Moved _ | DropBlocked _ _ | ShrLty _ _ | ResUniqLty _ _
  | MaybeMoved _ _ => True
  (* The contents of a shared-blocked place are sized, not at a fat position, or of
     [lty_ushapeb] at the position of the node. *)
  | ShrBlocked lt' _ => lty_uok (if lty_ushapeb lt' then k else uk_in k) lt'
  | UniqLty lt' _ => lty_uok URoot lt'
  | OwnPtrLty _ lt' => lty_uok (uk_own k) lt'
  | SumLty _ _ _ lt' => lty_uok (uk_in k) lt'
  | GStructLty _ u lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
      match lts with
      | +[] => True
      | lt' +:: lts' => lty_uok (uk_field k u (hnilb lts')) lt' ∧ go lts'
      end) _ lts
  | SliceLty lt' | ArrayLty _ lt' => lty_uok (uk_in k) lt'
  | SliceAtLty lt' _ lt_x => lty_uok (uk_in k) lt' ∧ lty_uok (uk_in k) lt_x
  | ConcatLty l r _ => lty_uok (uk_slice k) l ∧ lty_uok (uk_slice k) r
  | AsSliceLty _ _ lt' => lty_uok (uk_slice k) lt'
  | AsArrayLty _ _ _ lt' => lty_uok (uk_in k) lt'
  (* An unfolded union: its valid fields. *)
  | UnionLty _ _ lts =>
      foldr and True
        (hcmap (λ _ ol, match ol with Some lt => lty_uok (uk_in k) lt | None => True end) lts)
  (* The contents of an opened node need only their byte observation. *)
  | OpenedLty lt' _ _ _ => lty_uniq_bor_ok k lt'
  | SumAnyLty _ lts => foldr and True (hcmap (λ _ lt, lty_uok (uk_in k) lt) lts)
  end
```

**`wpos`** — a position: root, in a view, a slice part, a resolved referent, and its kind below unique borrows *(typing/lty_wf.v:45)*
```coq
Record wpos := WPos { wp_root: bool; wp_view: bool; wp_part: bool; wp_res: bool; wp_uk: ukind;
  wp_op: bool; wp_meta: bool }.
```

**`lty_wf_to`** — the premise of the conversions with an arbitrary new place type *(typing/lty_wf.v:1213)*
```coq
Definition lty_wf_to (s: wpos) {𝔄} (lt lt': lty 𝔄) : Prop := lty_wf_at s lt → lty_wf_at s lt'.
```

**`pctx_hnsl`** — the hole is not a whole part of a slice place (the generic conversions) *(typing/lty_wf.v:910)*
```coq
Fixpoint pctx_hnsl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  match K with
  | PHole | PShr _ _ => True
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PUniq _ K
  | PResUniq _ K | POpened _ _ _ K => pctx_hnsl K
  | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K => pctx_sstep K ∧ pctx_hnsl K
  | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_hnsl K
  end.
```

**`PctxVRoot`** — the context is rooted at a value (box, `&uniq`, `&shr`, resolved `&uniq`) *(typing/lpath.v:5517)*
```coq
Class PctxVRoot {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  pctx_vroot : match K with GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => True | _ => False end.
```

**`pctx_no_sum`** — no enum-variant step *(typing/lpath.v:1235)*
```coq
Fixpoint pctx_no_sum {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  match K with
  | PHole => True
  (* Nor in a struct with an unsized tail (whose root is unsized). *)
  | GPField _ u _ K _ => if u then False else pctx_no_sum K
  | GPOwn _ _ K | PUniq _ K | PShr _ K | PResUniq _ K => pctx_no_sum K
  | PSum _ _ _ _ _ | PUnionF _ _ _ _ _ _ | PConcatL _ _ _ | PConcatR _ _ _ | PElem _ _ | PAsSlice _ _ _
  | PAsArray _ _ _ _ | PSliceAt _ _ _ _ => False
  (* Nor in an opened node (whose folded type is fixed). *)
  | POpened _ _ _ _ => False
  end.
```

**`pctx_no_shr`** — structural: no `&shr` or resolved-`&uniq` step (`PctxNoShr K := pctx_no_shr K`) *(typing/lpath.v:1265)*
```coq
Fixpoint pctx_no_shr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
  | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_no_shr K
  | PUniq _ K => pctx_no_shr K
  | PShr _ _ | PResUniq _ _ => false
  end.
```

**`pctx_owned`** — structural: an owned path, through no reference (no `&uniq`, `&shr`, resolved `&uniq` or opened node; only boxes, fields, variants, union fields, slice steps) (`PctxOwnedPath K := pctx_owned K`) *(typing/lpath.v:1291)*
```coq
Fixpoint pctx_owned {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
  | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_owned K
  (* An opened node is only below a unique borrow. *)
  | PUniq _ _ | PShr _ _ | PResUniq _ _ | POpened _ _ _ _ => false
  end.
```

**`pctx_xseen`** — the exclusive bytes of the hole are seen by the frame: a field step of an unfolded union on the path has the hole in its region (no pointer step between them, `pctx_in_region`) *(typing/pctx_acc.v:1606)*
```coq
Fixpoint pctx_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => false
  | PUnionF _ _ _ _ _ K => pctx_in_region K || pctx_xseen K
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PElem _ K | PSliceAt _ _ _ K | PConcatL K _ _ | PConcatR _ K _
  | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K | PUniq _ K | PShr _ K | PResUniq _ K =>
      pctx_xseen K
  end.
```

**`slty_excl`** — the exclusive bytes of a place at a length `m` of a slice place (`Some n`: those of the elements below `n`; `None`: a sized place, or a slice place of unknown length, whose elements give none) *(typing/ltype.v:2144)*
```coq
Fixpoint slty_excl (m: option nat) {𝔄} (lt: lty 𝔄) : list nat :=
  match lt with
  | @UniqBlocked _ _ 𝔅 _ _ | @DropBlocked _ _ 𝔅 _ _ => seq 0 (syn_bsize 𝔅)
  | ShrBlocked lt' _ | OpenedLty lt' _ _ _ => slty_excl m lt'
  | AsSliceLty n _ lt' => slty_excl (Some n) lt'
  | AsArrayLty _ _ _ lt' => slty_excl None lt'
  | @GStructLty _ _ 𝔅l L u lts =>
      concat (zip_with (λ o ks, (λ k, o + k)%nat <$> ks) (struct_goffsets L u 𝔅l PMThin)
        (hcmap (λ _ lt, slty_excl None lt) lts))
  | @SumLty _ _ 𝔅l EL _ i lt' => (λ k, enum_offset EL 𝔅l i + k)%nat <$> slty_excl None lt'
  | @SliceLty _ _ 𝔅 lt' =>
      match m with
      | Some n => concat ((λ j, (λ k, j * syn_bsize 𝔅 + k)%nat <$> slty_excl None lt') <$> seq 0 n)
      | None => []
      end
  | @ArrayLty _ _ 𝔅 n lt' =>
      concat ((λ j, (λ k, j * syn_bsize 𝔅 + k)%nat <$> slty_excl None lt') <$> seq 0 n)
  | @ConcatLty _ _ 𝔅 l r px =>
      match m with
      | Some n => slty_excl (Some (px_len px n `min` n)) l ++
          ((λ k, px_len px n * syn_bsize 𝔅 + k)%nat <$> slty_excl (Some (n - px_len px n)) r)
      | None => slty_excl None l ++ ((λ k, px_len px 0 * syn_bsize 𝔅 + k)%nat <$> slty_excl None r)
      end
  | @SliceAtLty _ _ 𝔅 lt0 px lt_x =>
      match m with
      | Some n => ((λ k, px_len px 0 * syn_bsize 𝔅 + k)%nat <$> slty_excl None lt_x) ++
          concat ((λ j, if decide (j = px_len px 0) then [] else
            (λ k, j * syn_bsize 𝔅 + k)%nat <$> slty_excl None lt0) <$> seq 0 n)
      | None => (λ k, px_len px 0 * syn_bsize 𝔅 + k)%nat <$> slty_excl None lt_x
      end
  | @UnionLty _ _ 𝔅l UL _ lts => union_excl UL 𝔅l
      (hcmap (λ _ ol, match ol with Some lt => slty_excl None lt | None => [] end) lts)
  (* An enum at any variant: the exclusive bytes of every component at its offset (those of
     the variant of the value are [slty_vexcl]). *)
  | @SumAnyLty _ _ 𝔅l EL lts =>
      concat (imap (λ j ks, (λ k, enum_offset EL 𝔅l j + k)%nat <$> ks) (hcmap (λ _ lt, slty_excl None lt) lts))
  | _ => []
  end.
```

**`lty_excl`** — the exclusive bytes of a place, relative to its location: the bytes of its blocked and drop-blocked leaves (they own their bytes in memory at any backend); none below a pointer; at an enum at any variant, those of every component at its offset (an over-approximation: in memory only the component of the variant of the value owns its bytes) *(typing/ltype.v:2184)*
```coq
Notation lty_excl lt := (slty_excl None lt).
```

**`union_excl`** — the exclusive bytes of the fields of a union at their offsets (those in the range of the field) *(typing/ltype.v:2134)*
```coq
Definition union_excl (UL: union_layout) (𝔅l: syn_typel) (Xs: list (list nat)) : list nat :=
  concat (imap (λ j ks, (λ k, union_offset UL 𝔅l j + k)%nat <$>
    filter (λ k, k < default 0%nat ((syn_bsize <$> 𝔅l) !! j))%nat ks) Xs).
```

**`pctx_wty`** — the place type after a write: any place that owns its bytes (`lty_forget`, compound places included) becomes a leaf of its folded type, or, on an owned path without sums, of any type of the same layout *(typing/place_write.v:66)*
```coq
Inductive pctx_wty {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    ∀ {𝔅' 𝔄'}, lty 𝔅 → type 𝔅' → pctx 𝔅' 𝔄' → (~~𝔄 → ~~𝔅' → ~~𝔄') → Prop :=
| pctx_wty_keep (lt: lty 𝔅) : PctxUExcl K → lty_forget lt → pctx_wty K lt (lty_fold lt) K (pctx_set K)
| pctx_wty_retype (lt: lty 𝔅) {𝔅'} (ty': type 𝔅') :
    lty_forget lt → pctx_owned K → pctx_no_sum K →
    ty_bsize ty' = lty_size lt → ty_align ty' = syn_align 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    pctx_wty K lt ty' (pctx_retype K 𝔅') (pctx_reset K).
```

**`lty_wres`** — the old contents of a write can be resolved *(typing/place_write.v:125)*
```coq
Definition lty_wres {𝔅} (E: elctx) (L: llctx) (lt: lty 𝔅) (Φ: ~~𝔅 → proph_asn → Prop) :
    Prop :=
  match lt in lty 𝔅 return (~~𝔅 → proph_asn → Prop) → Prop with
  | OfTy ty => λ Φ, resolve E L ty Φ
  | _ => λ Φ, ∀ x π, Φ x π
  end Φ.
```

**`lty_sleaf`** — a leaf can be shared at `α` (and what remains); in the owned part, also a sized compound place as a whole (`lty_sleaf_comp`) *(typing/place_share.v:199)*
```coq
Inductive lty_sleaf {𝔄} (E: elctx) (L: llctx) (α: lft) :
    bool → lty 𝔄 → type 𝔄 → lty 𝔄 → Prop :=
| lty_sleaf_ofty ty :
    elctx_sat E L (ty_outlives_E ty α) → lctx_lft_alive E L α →
    lty_sleaf E L α true (OfTy ty) ty (ShrBlocked (OfTy ty) α)
| lty_sleaf_view ty : lty_sleaf E L α false (OfTy ty) ty (OfTy ty)
(* A shared-blocked place (at [β ⊒ α]) is shared again from its shared view, at its folded
   type; the place does not change. *)
| lty_sleaf_shrblk b lt β :
    lctx_lft_incl E L α β → lty_shrin lt →
    lty_sleaf E L α b (ShrBlocked lt β) (lty_fold lt) (ShrBlocked lt β)
(* A sized compound place, shared as a whole ([lty_shrok]; its shared value is the value of
   the place, by the exactness of its byte tree), becomes shared-blocked. *)
| lty_sleaf_comp lt :
    lty_leafb lt = false → lty_is_cpd lt → syn_sized 𝔄 → lctx_lft_alive E L α →
    lty_shrok E L α lt →
    lty_sleaf E L α true lt (lty_fold lt) (ShrBlocked lt α).
```

**`lty_shrok`** — a compound place shareable as a whole at `α`: its contents (`lty_shrin`) and the lifetime conditions (`lty_shr_bor_ok`) *(typing/place_share.v:83)*
```coq
Definition lty_shrok (E: elctx) (L: llctx) (α: lft) {𝔄} (lt: lty 𝔄) : Prop :=
  lty_shrin lt ∧ lty_shr_bor_ok E L α lt.
```

**`lty_shrinb`** — the contents of a shared-blocked compound place (structs without a tail and enums at a variant whose fields and payloads are sized, structs with a slice-place tail (`ltys_tshrin`), the slice place of an array with its array and split-slice nodes, slices of folded elements, unblocked and shared-blocked leaves, shared references, resolved leaves (`OfRes`, shared by `ty_share_res`), boxes with sized pointees or slice-place pointees of sized elements, unfolded unions whose valid fields are sized (exactly shareable: the shared value of an unfolded union is its value), and with `u = true` (`lty_ushrin`) unique borrows whose referents are leaves or sized shared-blocked compound places shareable inside without unique borrows (`lty_ucpd`: boxes and unions allowed, `lty_nouq`) and resolved unique borrows whose referents are sized leaves (`lty_ruleaf`) or exactly shareable compound places of `lty_vcl` (structs without a tail, boxes with sized pointees, enums at a variant, unfolded unions whose valid fields have known bytes); no moved-out, blocked or opened node); `lty_shrin` is `lty_shrinb false` *(typing/lty_wf.v:218)*
```coq
Fixpoint lty_shrinb (u: bool) {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | OfTy _ | ShrLty _ _ => True
  (* A resolved leaf: its resolved ownership is shared ([ty_share_res]). *)
  | OfRes _ => True
  (* A unique borrow with a leaf referent: its shared value has the depths and the index of
     its body. *)
  (* Or with a shared-blocked compound referent ([lty_ucpd]). *)
  | UniqLty lt' _ => u = true ∧ (lty_uleaf lt' ∨
      match lt' with
      | @ShrBlocked _ _ 𝔅 lt'' _ => lty_ofty lt'' = false ∧ syn_sized 𝔅 ∧ lty_is_cpd lt'' ∧
          lty_uok UIn lt'' ∧ lty_shrinb true lt'' ∧ lty_nouq lt''
      | _ => False
      end)
  (* A resolved unique borrow with a sized referent: a leaf ([lty_ruleaf]: it keeps what the
     sharing of the borrow needs, [res_upers]), or a compound place whose view gives its
     shared view ([lty_vcl]), exactly shareable (its node keeps the observation of the
     resolution at the denotation of the referent); its
     shared value has the depths and the index of its body. *)
  | @ResUniqLty _ _ 𝔅 lt' _ => u = true ∧ syn_sized 𝔅 ∧ (lty_ruleaf lt' = Some true ∨
      lty_is_cpd lt' ∧ lty_vcl lt' ∧ lty_shrinb false lt')
  | @ShrBlocked _ _ 𝔅 lt' _ =>
      lty_shrinb u lt' ∧ (lty_ofty lt' = false → syn_sized 𝔅 ∧ lty_is_cpd lt')
  | @GStructLty _ _ 𝔄l _ u' lts => (if u' then ltys_tshrin lts else forallb syn_sized 𝔄l) ∧
      (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_shrinb u lt' ∧ go lts'
        end) _ lts
  | @SumLty _ _ 𝔅l _ _ i lt' => syn_sized (𝔅l !!ₗ i) ∧ lty_shrinb u lt'
  (* A box with a sized pointee, or with a slice place of sized elements as its pointee: its
     shared value has the location and the bytes of the refinement
     ([prfn_sval]). *)
  | @OwnPtrLty _ _ 𝔅 _ lt' => (syn_sized 𝔅 ∨ lty_sshape lt' ∧ lty_esized lt') ∧ lty_shrinb u lt'
  (* An unfolded union whose valid fields are sized: its shared value has the
     chunks of the refinement and the shared values of the valid fields ([prfn_sval]). *)
  | UnionLty _ _ lts => foldr and True
      (hcmap (λ 𝔅 ol, match ol with Some lt' => syn_sized 𝔅 ∧ lty_shrinb u lt' | None => True end) lts)
  (* The elements of a slice place are folded (the columns of unfolded elements are shared
     separately). *)
  | SliceLty lt' => lty_ofty lt' = true
  (* The contents of the slice nodes are exactly shareable. *)
  | @AsSliceLty _ _ 𝔅 _ _ ty lt' =>
      syn_sized 𝔅 ∧ lty_fold lt' = slice_ty ty ∧ lty_sshape lt' ∧ lty_shrinb false lt'
  | ArrayLty _ lt' => lty_shrinb false lt'
  | ConcatLty l r _ => lty_fold r = lty_fold l ∧ lty_shrinb false l ∧ lty_shrinb false r
  | _ => False
  end.
```

**`lty_nouq`** — no unique borrow and no resolved unique borrow inside a place *(typing/lty_wf.v:163)*
```coq
Fixpoint lty_nouq {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | UniqLty _ _ | ResUniqLty _ _ => False
  | ShrBlocked lt' _ | OwnPtrLty _ lt' | SumLty _ _ _ lt'
  | SliceLty lt' | ArrayLty _ lt' | AsSliceLty _ _ lt' => lty_nouq lt'
  | UnionLty _ _ lts => foldr and True
      (hcmap (λ _ ol, match ol with Some lt' => lty_nouq lt' | None => True end) lts)
  | GStructLty _ _ lts =>
      (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_nouq lt' ∧ go lts'
        end) _ lts
  | ConcatLty l r _ | SliceAtLty l _ r => lty_nouq l ∧ lty_nouq r
  | _ => True
  end.
```

**`ltys_tshrin`** — the fields of a struct with an unsized tail shared as a whole: the head fields sized, the last one a slice place of sized elements *(typing/lty_wf.v:211)*
```coq
Fixpoint ltys_tshrin {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
  match lts with
  | +[] => False
  | @hcons _ _ 𝔅 _ lt lts' => if hnilb lts' then lty_sshape lt ∧ lty_esized lt
      else syn_sized 𝔅 ∧ ltys_tshrin lts'
  end.
```

**`lty_ushapeb`** — the unsized compound places shared as a whole at a fat position (`ShrBlocked` at the flag of a fat position): slice place types, and structs with an unsized tail whose last field is one *(typing/ltype.v:777)*
```coq
Definition lty_ushapeb {𝔄} (lt: lty 𝔄) : bool :=
  match lt with
  | GStructLty _ u lts => u && ltys_lsshapeb lts
  | _ => lty_sshapeb lt
  end.
```

**`prfn_sval`** — the shared value of a place shared as a whole: the value of its refinement as it is in memory, up to the depths and indices of the nested unique borrows (the unfolded boxes at the location and bytes of the refinement), the unfolded unions at the chunks of the refinement (which agree with the current bytes of their fields) and shared values of their valid fields *(typing/bytes_layout.v:1843)*
```coq
Fixpoint prfn_sval {𝔄} : prfn 𝔄 → ~~𝔄 → Prop :=
  match 𝔄 return prfn 𝔄 → ~~𝔄 → Prop with
  | uniq_borₛ 𝔅 => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr (l', r', ξi) => match y with
          (l, y0, ξ, _, _, _) => l = l' ∧ prfn_sval r' y0 ∧ ξ = ξi end
      end
  | boxₛ 𝔅 => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr (l', bs, r') => y.1 = (l', bs) ∧ prfn_sval r' y.2
      end
  | enumₛ _ 𝔅l => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr s =>
          (fix go (𝔅l: list syn_type) :
              psum (λ 𝔅, prfn 𝔅) 𝔅l → psum (~~) 𝔅l → Prop :=
             match 𝔅l return psum (λ 𝔅, prfn 𝔅) 𝔅l → psum (~~) 𝔅l → Prop with
             | [] => λ _ _, False
             | 𝔅 :: 𝔅l' => λ s y, match s, y with
                 | inl r', inl y' => prfn_sval r' y'
                 | inr s', inr y' => go 𝔅l' s' y'
                 | _, _ => False
                 end
             end) 𝔅l s y
      end
  | unionₛ UL 𝔅l => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr s => y.1 = s.1 ∧
          (fix go (𝔅l: list syn_type) :
              plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → plist (λ 𝔅, option (~~𝔅)) 𝔅l → Prop :=
             match 𝔅l return plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → plist (λ 𝔅, option (~~𝔅)) 𝔅l → Prop with
             | [] => λ _ _, True
             | 𝔅 :: 𝔅l' => λ rs ys,
                 match phd rs, phd ys with
                 | Some r', Some z => prfn_sval r' z
                 | None, None => True
                 | _, _ => False
                 end ∧ go 𝔅l' (ptl rs) (ptl ys)
             end) 𝔅l s.2 y.2
      end
  | gstructₛ _ _ 𝔅l => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr rs =>
          (fix go (𝔅l: list syn_type) : plist (λ 𝔅, prfn 𝔅) 𝔅l → plist (~~) 𝔅l → Prop :=
             match 𝔅l return plist (λ 𝔅, prfn 𝔅) 𝔅l → plist (~~) 𝔅l → Prop with
             | [] => λ _ _, True
             | 𝔅 :: 𝔅l' => λ rs ys, prfn_sval (phd rs) (phd ys) ∧ go 𝔅l' (ptl rs) (ptl ys)
             end) 𝔅l rs y
      end
  | sliceₛ 𝔅 => λ r y, match r with
      | inl lr => lr = PlaceIn y
      | inr es => Forall2 (λ r' y', prfn_sval r' y') es y
      end
  | _ => λ r y, match r with inl lr => lr = PlaceIn y | inr e => match e with end end
  end.
```

**`lty_ruleaf`** — the whole referents of resolved unique borrows: leaves that keep what the sharing of the borrow needs (`Some true`: unblocked leaves and shared references), compound referents (`Some false`), and leaves that are never whole referents of a resolved borrow (`None`) *(typing/ltype.v:749)*
```coq
Definition lty_ruleaf {𝔄} (lt: lty 𝔄) : option bool :=
  match lt with
  | OfTy _ | ShrLty _ _ => Some true
  | UniqBlocked _ _ | OfRes _ | ResUniqLty _ _ | Moved _ | DropBlocked _ _
  | MaybeMoved _ _ => None
  | ShrBlocked lt' _ => if lty_ofty lt' then None else Some false
  | _ => Some false
  end.
```

**`lty_shr_bor_ok`** — the lifetime conditions of a compound share at `α`: the types of the leaves outlive `α`, `α` is included in the lifetimes of the parts shared earlier *(typing/place_share.v:59)*
```coq
Fixpoint lty_shr_bor_ok (E: elctx) (L: llctx) (α: lft) {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | OfTy ty | OfRes ty => elctx_sat E L (ty_outlives_E ty α)
  | ShrLty lt' κ => elctx_sat E L (ty_outlives_E (shr_ty κ (lty_fold lt')) α)
  | UniqLty lt' κ => elctx_sat E L (ty_outlives_E (uniq_ty κ (lty_fold lt')) α) ∧ lty_shr_bor_ok E L α lt'
  (* A compound referent is viewed at the lifetimes of its shared-blocked parts. *)
  | ResUniqLty lt' κ => elctx_sat E L (ty_outlives_E (uniq_ty κ (lty_fold lt')) α) ∧
      match lty_ruleaf lt' with Some false => lctx_lft_incl E L α (lty_rlft lt') | _ => True end
  | ShrBlocked _ β => lctx_lft_incl E L α β
  | GStructLty _ _ lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
      match lts with
      | +[] => True
      | lt' +:: lts' => lty_shr_bor_ok E L α lt' ∧ go lts'
      end) _ lts
  | SumLty _ _ _ lt' | SliceLty lt' | ArrayLty _ lt' | AsSliceLty _ _ lt' | OwnPtrLty _ lt' =>
      lty_shr_bor_ok E L α lt'
  | UnionLty _ _ lts => foldr and True
      (hcmap (λ _ ol, match ol with Some lt' => lty_shr_bor_ok E L α lt' | None => True end) lts)
  | ConcatLty l r _ => lty_shr_bor_ok E L α l ∧ lty_shr_bor_ok E L α r
  | _ => True
  end.
```

**`lty_scomp`** — the compound places shared as a whole below no shared reference and no resolved unique borrow: a sized compound place that may contain unique borrows with leaf referents, unfolded boxes and unfolded unions (`lty_ushrin`), a slice place at a fat position (the whole referent of the innermost `&uniq`, or a hole on a tail path below the last pointer step: the pointee of a box at any depth, the slice tail of a struct; `pctx_falign`), with parts shared earlier, and a struct with an unsized tail whose tail is a slice place (sized head fields and tail elements, `lty_shrok`) *(typing/place_share_comp.v:2750)*
```coq
Inductive lty_scomp (E: elctx) (L: llctx) (α: lft) {𝔄} : ∀ {𝔅}, pctx 𝔅 𝔄 → lty 𝔅 → Prop :=
| scomp_sized {𝔅} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) :
    lty_leafb lt = false → lty_is_cpd lt → lty_ushrin lt → lty_shr_bor_ok E L α lt →
    lty_scomp E L α K lt
| scomp_slice {𝔅} (K: pctx (sliceₛ 𝔅) 𝔄) (lt: lty (sliceₛ 𝔅)) :
    pctx_falign K → pctx_hnsl K → lty_sshape lt → syn_sized 𝔅 → lty_shrok E L α lt →
    lty_scomp E L α K lt
| scomp_tstruct {𝔄lb 𝔅} SL (K: pctx (tstructₛ SL (𝔄lb ++ [sliceₛ 𝔅])) 𝔄)
    (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)) :
    pctx_falign K → pctx_hnsl K → lty_shrok E L α (GStructLty SL true (lb h++ +[lt])) →
    lty_scomp E L α K (GStructLty SL true (lb h++ +[lt])).
```

**`shr_comp_val`** — the value of the new reference of `type_share_place_comp_instr`: at a thin place a shared value of the place (`prfn_sval` of its refinement), at a fat place the value of the place *(typing/place_share_comp.v:2735)*
```coq
Definition shr_comp_val {𝔅} (r: prfn 𝔅) (x y: ~~𝔅) : Prop :=
  match syn_kind 𝔅 with MKThin => prfn_sval r y | _ => y = x end.
```

**`pctx_falign`** — the fat holes at which a slice place is shared as a whole: the whole referent of the innermost unique borrow (aligned by `cpd_meta`) and the holes on a tail path below the last pointer step (`pctx_ltail`; aligned by the facts of that pointer, `oroot_ok` or `cpd_meta`) *(typing/place_share_comp.v:1823)*
```coq
Definition pctx_falign {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  pctx_uend K ≠ None ∨ pctx_ltail K = true.
```

**`lty_leafb`** — the leaves of place types (unblocked, blocked, shared-blocked) *(typing/ltype.v:722)*
```coq
Definition lty_leafb {𝔄} (lt: lty 𝔄) : bool :=
  match lt with OfTy _ | UniqBlocked _ _ | ShrBlocked _ _ => true | _ => false end.
```

**`pctx_vsleaf`** — the shareable leaves in the view of a resolved unique borrow *(typing/place_share.v:224)*
```coq
Fixpoint pctx_vsleaf {𝔅 𝔄} (E: elctx) (L: llctx) (K: pctx 𝔅 𝔄) (α: lft) :
    lty 𝔅 → type 𝔅 → Prop :=
  match K in pctx 𝔅 𝔄 return lty 𝔅 → type 𝔅 → Prop with
  | PHole => λ lt ty, lty_sleaf E L α false lt ty lt
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K | POpened _ _ _ K =>
      pctx_vsleaf E L K α
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_vsleaf E L K α
  | PShr _ _ => λ lt ty, ty = lty_fold lt
  | PResUniq _ _ => λ _ _, False
  end.
```

**`pctx_vcsleaf`** — a compound place shared as a whole in a view, at any hole (through boxes and nested unique borrows; below a shared reference as any place), at `α` included in the lifetimes of its shared-blocked leaves *(typing/place_share.v:239)*
```coq
Definition pctx_vcsleaf {𝔅 𝔄} (E: elctx) (L: llctx) (K: pctx 𝔅 𝔄) (α: lft) (lt: lty 𝔅)
    (ty: type 𝔅) : Prop :=
  lty_compb lt = true ∧ lty_vcleaf 𝔅 lt ∧ lctx_lft_incl E L α (lty_rlft lt) ∧ ty = lty_fold lt.
```

**`pctx_rsleaf`** — the shareable places in the view of a resolved referent: `pctx_vsleaf`, and for a compound node also `pctx_vcsleaf` *(typing/place_share.v:245)*
```coq
Definition pctx_rsleaf {𝔅 𝔄} (E: elctx) (L: llctx) (K: pctx 𝔅 𝔄) (α: lft) (lt: lty 𝔅)
    (ty: type 𝔅) : Prop :=
  if lty_compb lt then pctx_vsleaf E L K α lt ty ∨ pctx_vcsleaf E L K α lt ty
  else pctx_vsleaf E L K α lt ty.
```

**`pctx_sleaf`** — the focus can be shared at `α` (and what remains of the place) *(typing/place_share.v:258)*
```coq
Fixpoint pctx_sleaf {𝔅 𝔄} (E: elctx) (L: llctx) (K: pctx 𝔅 𝔄) (α: lft) :
    lty 𝔅 → type 𝔅 → lty 𝔅 → Prop :=
  match K in pctx 𝔅 𝔄 return lty 𝔅 → type 𝔅 → lty 𝔅 → Prop with
  | PHole => lty_sleaf E L α true
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K | POpened _ _ _ K =>
      pctx_sleaf E L K α
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_sleaf E L K α
  | PShr _ _ => λ lt ty lt', ty = lty_fold lt ∧ lt' = lt
  | PResUniq _ K => λ lt ty lt', pctx_rsleaf E L K α lt ty ∧ lt' = lt
  end.
```

**`lty_num_skips`** — the number of steps of a share: none for a leaf, `lty_scnt` for a compound place *(typing/place_share.v:185)*
```coq
Definition lty_num_skips {𝔄} (lt: lty 𝔄) : nat := if lty_leafb lt then 0 else lty_scnt lt.
```

**`lty_scnt`** — one step for each unblocked leaf (each element of an array place), slice place (the steps of one element, for all its elements) and struct node (a receipt and a credit each) *(typing/place_share.v:173)*
```coq
Fixpoint lty_scnt {𝔄} (lt: lty 𝔄) : nat :=
  match lt with
  | OfTy _ | OfRes _ | ShrLty _ _ | UniqLty _ _ => 1
  | SliceLty lt => lty_scnt lt
  | GStructLty _ _ lts => S (hsum (λ _ lt, lty_scnt lt) lts)
  | SumLty _ _ _ lt | OwnPtrLty _ lt => S (lty_scnt lt)
  | UnionLty _ _ lts => S (hsum (λ _ ol, match ol with Some lt => lty_scnt lt | None => 0 end) lts)
  | ArrayLty n lt => n * lty_scnt lt
  | ConcatLty l r _ => lty_scnt l + lty_scnt r
  | AsSliceLty _ _ lt => S (lty_scnt lt)
  | _ => 0
  end.
```

**`lty_vslft`** — the lifetime of the shared view of a leaf in a view at `κ` (intersected with that of a shared-blocked leaf, or with `lty_rlft` for a compound node) *(typing/place_share.v:302)*
```coq
Definition lty_vslft {𝔄} (κ: lft) (lt: lty 𝔄) : lft :=
  if lty_compb lt then κ ⊓ lty_rlft lt else match lt with ShrBlocked _ β => κ ⊓ β | _ => κ end.
```

**`lty_esized`** — a place of a type with a length has sized elements *(typing/ltype.v:6289)*
```coq
Definition lty_esized {𝔄} (lt: lty 𝔄) : Prop :=
  match 𝔄 with sliceₛ 𝔅 => syn_sized 𝔅 | _ => False end.
```

**`lty_vcleaf`** — a compound place shared as a whole in a view (structs without a tail whose fields are sized, the slice place of an array, unfolded boxes with sized pointees or slice-place pointees of sized elements (`vcleaf_sbox`), enums at a variant whose payload is sized, unfolded unions whose valid fields have known bytes (`ultys_vcleaf`, `lty_vknown`); unblocked and shared-blocked leaves) *(typing/place_res_ops.v:3374)*
```coq
Inductive lty_vcleaf : ∀ 𝔄, lty 𝔄 → Prop :=
| vcleaf_ofty {𝔄} (ty: type 𝔄) : lty_vcleaf 𝔄 (OfTy ty)
| vcleaf_shrblk {𝔄} (lt: lty 𝔄) β : lty_shrin lt → lty_vcleaf 𝔄 (ShrBlocked lt β)
| vcleaf_struct {𝔄l} (Ly: struct_layout) (lts: hlist lty 𝔄l) :
    forallb syn_sized 𝔄l → ltys_vcleaf 𝔄l lts → lty_vcleaf _ (GStructLty Ly false lts)
| vcleaf_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) :
    syn_sized 𝔄 → lty_fold lt = slice_ty ty → slty_vcleaf _ lt →
    lty_vcleaf _ (AsSliceLty n ty lt)
| vcleaf_box {𝔄} n (lt: lty 𝔄) : syn_sized 𝔄 → lty_vcleaf 𝔄 lt → lty_vcleaf _ (OwnPtrLty n lt)
| vcleaf_sbox {𝔄} n (lt: lty (sliceₛ 𝔄)) :
    syn_sized 𝔄 → slty_vcleaf _ lt → lty_vcleaf _ (OwnPtrLty n lt)
| vcleaf_sum {𝔄l} (EL: enum_layout) (tyl: typel 𝔄l) (i: fin (length 𝔄l)) (lt: lty (𝔄l !!ₗ i)) :
    syn_sized (𝔄l !!ₗ i) → lty_vcleaf _ lt → lty_vcleaf _ (SumLty EL tyl i lt)
| vcleaf_union {𝔄l} (UL: union_layout) (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
    ultys_vcleaf 𝔄l lts → lty_vcleaf _ (UnionLty UL tyl lts)
with ltys_vcleaf : ∀ 𝔄l, hlist lty 𝔄l → Prop :=
| vcleafs_nil : ltys_vcleaf [] +[]
| vcleafs_cons {𝔄 𝔄l} (lt: lty 𝔄) (lts: hlist lty 𝔄l) :
    lty_vcleaf 𝔄 lt → ltys_vcleaf 𝔄l lts → ltys_vcleaf (𝔄 :: 𝔄l) (lt +:: lts)
with slty_vcleaf : ∀ 𝔄, lty 𝔄 → Prop :=
| svcleaf_array {𝔄} n (lt: lty 𝔄) : lty_vcleaf 𝔄 lt → slty_vcleaf _ (ArrayLty n lt)
| svcleaf_concat {𝔄} (l r: lty (sliceₛ 𝔄)) px :
    lty_fold r = lty_fold l → slty_vcleaf _ l → slty_vcleaf _ r → slty_vcleaf _ (ConcatLty l r px)
with ultys_vcleaf : ∀ 𝔄l, hlist (λ 𝔅, option (lty 𝔅)) 𝔄l → Prop :=
| uvcleafs_nil : ultys_vcleaf [] +[]
| uvcleafs_none {𝔄 𝔄l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
    ultys_vcleaf 𝔄l lts → ultys_vcleaf (𝔄 :: 𝔄l) (None +:: lts)
| uvcleafs_some {𝔄 𝔄l} (lt: lty 𝔄) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
    lty_vknown lt → lty_vcleaf 𝔄 lt → ultys_vcleaf 𝔄l lts →
    ultys_vcleaf (𝔄 :: 𝔄l) (Some lt +:: lts).
```

**`lty_res`** — (semantic) resolving `lt` into `lt'` in `k` steps gives the prophecy fact `Φ` *(typing/place_res_rslv.v:106)*
```coq
Record lty_res `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt lt': lty 𝔄) (k: nat)
    (Φ: ~~𝔄 → blk_map → lpath → proph_asn → Prop) : Prop := …
```

**`vroot_res`** — (semantic) the same at the root of a place rooted at a value *(typing/place_res_rslv.v:720)*
```coq
Record vroot_res `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt lt': lty 𝔄) (k: nat)
    (Φ: ~~𝔄 → blk_map → proph_asn → Prop) : Prop := …
```

**`lty_blk_plain`** — every leaf is blocked or of a prophecy-independent type (`proph_indep`) *(typing/lpath.v:2535)*
```coq
Fixpoint lty_blk_plain {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | UniqBlocked _ _ => True
  | @OfTy _ _ 𝔅 _ => proph_indep 𝔅
  | ShrBlocked lt _ => lty_blk_plain lt
  | UniqLty lt _ | OwnPtrLty _ lt | SumLty _ _ _ lt => lty_blk_plain lt
  | UnionLty _ _ lts =>
      foldr and True (hcmap (λ _ ol, match ol with Some lt => lty_blk_plain lt | None => True end) lts)
  | GStructLty _ _ lts => foldr and True (hcmap (λ _ lt, lty_blk_plain lt) lts)
  | SliceLty lt => lty_blk_plain lt
  | SliceAtLty lt _ lt_x => lty_blk_plain lt ∧ lty_blk_plain lt_x
  | @ArrayLty _ _ 𝔅 _ lt => lty_blk_plain lt ∧ proph_indep 𝔅
  | ConcatLty lt1 lt2 _ => lty_blk_plain lt1 ∧ lty_blk_plain lt2
  | AsSliceLty _ _ lt => lty_sshape lt ∧ lty_blk_plain lt
  | SumAnyLty _ lts => foldr and True (hcmap (λ _ lt, lty_blk_plain lt) lts)
  | _ => False
  end.
```

**`proph_indep`** — the values of a syntactic type do not depend on prophecies *(typing/lpath.v:2517)*
```coq
Definition proph_indep (𝔄: syn_type) : Prop := ∀ (x: ~~𝔄) π π', vπ x π = vπ x π'.
```

**`lty_no_opened`** — no opened node in the place (the only condition of the giveup rules on the place; every whole referent of a unique borrow, the blocked ones included, can be given up) *(typing/ltype.v:6248)*
```coq
Fixpoint lty_no_opened {𝔄} (lt: lty 𝔄) : bool :=
  match lt with
  | UniqLty lt' _ | OwnPtrLty _ lt' | SumLty _ _ _ lt' | SliceLty lt' | ArrayLty _ lt'
  | AsSliceLty _ _ lt' | ShrBlocked lt' _ | AsArrayLty _ _ _ lt' => lty_no_opened lt'
  | SliceAtLty lt' _ lt_x => lty_no_opened lt' && lty_no_opened lt_x
  | UnionLty _ _ lts =>
      foldr andb true
        (hcmap (λ _ ol, match ol with Some lt => lty_no_opened lt | None => true end) lts)
  | OpenedLty _ _ _ _ => false
  | GStructLty _ _ lts | SumAnyLty _ lts => foldr andb true (hcmap (λ _ lt, lty_no_opened lt) lts)
  | ConcatLty lt1 lt2 _ => lty_no_opened lt1 && lty_no_opened lt2
  | _ => true
  end.
```

**`lty_sbl`** — the intersection of the lifetimes of the shared-blocked leaves *(typing/place_res_view.v:660)*
```coq
Fixpoint lty_sbl {𝔄} (lt: lty 𝔄) : lft :=
  match lt with
  | ShrBlocked _ α => α
  | UniqLty lt' _ | OwnPtrLty _ lt' | SumLty _ _ _ lt' => lty_sbl lt'
  | GStructLty _ _ lts | SumAnyLty _ lts => lft_intersect_list (hcmap (λ _ lt, lty_sbl lt) lts)
  | UnionLty _ _ lts => lft_intersect_list (hcmap (λ _ ol,
      match ol with Some lt => lty_sbl lt | None => static end) lts)
  | SliceLty lt' | ArrayLty _ lt' | AsSliceLty _ _ lt' | AsArrayLty _ _ _ lt' => lty_sbl lt'
  | ConcatLty lt1 lt2 _ | SliceAtLty lt1 _ lt2 => lty_sbl lt1 ⊓ lty_sbl lt2
  | _ => static
  end.
```

**`sized_meta`** — the layout metadata of a sized type: MiniRust type, cell region, possible bytes *(lang/minirust.v:3982)*
```coq
Record sized_meta := SM { sm_mty : mty; sm_cells : cell_region; sm_pbytes : pbytes }.
```

**`syn_meta`** — the layout metadata of a syntactic type (one fixpoint) *(prophecy/syn_type.v:1010)*
```coq
Fixpoint syn_meta (𝔄: syn_type) : layout_meta :=
  match 𝔄 with
  | intₛ it => plain_meta (MInt it)
  | boolₛ => plain_meta MBool
  | thin_ptrₛ | exec_funₛ _ => plain_meta (ptr_mty MKThin)
  | at_thin_ptrₛ 𝔄 =>
      plain_meta (MPtr (at_thin_ptr_pt 𝔄 (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄))))
  | uniq_borₛ 𝔄 | uniq_dropₛ 𝔄 =>
      plain_meta (MPtr (PTRef Mutable (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄))))
  | boxₛ 𝔄 => plain_meta (MPtr (PTBox (syn_pointee (syn_meta 𝔄) (syn_inhabited 𝔄) (syn_freeze 𝔄))))
  | rptrₛ k => plain_meta (ptr_mty k)
  | vtable_ptrₛ => plain_meta (MPtr PTVTablePtr)
  | gstructₛ L u 𝔄l => if u then gtail_meta L ((λ 𝔄, syn_meta 𝔄) <$> 𝔄l) else
      struct_meta L ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l)
      ((λ 𝔄, lm_cells (syn_meta 𝔄)) <$> 𝔄l) ((λ 𝔄, lm_pbytes (syn_meta 𝔄)) <$> 𝔄l)
  | enumₛ EL 𝔄l => enum_meta EL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l)
      ((λ 𝔄, lm_cells (syn_meta 𝔄)) <$> 𝔄l) ((λ 𝔄, lm_pbytes (syn_meta 𝔄)) <$> 𝔄l)
  | uninit_lmₛ lm => `lm
  | pcellₛ lm => `lm
  | sliceₛ 𝔄 => slice_meta (syn_meta 𝔄)
  | dynₛ _ => LMDyn false
  | unionₛ UL 𝔄l => union_meta UL ((λ 𝔄, lm_mty (syn_meta 𝔄)) <$> 𝔄l)
      ((λ 𝔄, lm_cells (syn_meta 𝔄)) <$> 𝔄l)
  | _ => plain_meta zst_mty
  end.
```

**`syn_pointee`** — the pointee information of a safe pointer: the layout strategy of the pointee's metadata (`lm_pointee_ls`), its inhabitedness and whether it is `Freeze` *(prophecy/syn_type.v:997)*
```coq
Definition syn_pointee (lm: layout_meta) (inh frz: bool) : pointee_info :=
  PointeeInfo (lm_pointee_ls lm) inh frz.
```

**`syn_inhabited`** — structural inhabitedness: a struct (or tuple, array) is inhabited if all its fields are, an enum if one of its variants is, every other syntactic type is *(prophecy/syn_type.v:974)*
```coq
Fixpoint syn_inhabited (𝔄: syn_type) : bool :=
  match 𝔄 with
  | gstructₛ _ _ 𝔄l => forallb syn_inhabited 𝔄l
  | enumₛ _ 𝔄l => existsb syn_inhabited 𝔄l
  | _ => true
  end.
```

**`syn_freeze`** — structural `Freeze`: false for a cell and a trait object, a struct, enum, union or slice is `Freeze` if all its fields (elements) are, every other syntactic type (pointers and boxes whatever their pointee) is *(prophecy/syn_type.v:986)*
```coq
Fixpoint syn_freeze (𝔄: syn_type) : bool :=
  match 𝔄 with
  | pcellₛ _ | dynₛ _ => false
  | gstructₛ _ _ 𝔄l | enumₛ _ 𝔄l | unionₛ _ 𝔄l => forallb syn_freeze 𝔄l
  | sliceₛ 𝔄 => syn_freeze 𝔄
  | _ => true
  end.
```

**`at_thin_ptr_pt`** — the pointer type of an `at_thin_ptrₛ` value: a function pointer, a raw pointer for a join handle, a stand-alone vtable pointer, otherwise a shared reference *(prophecy/syn_type.v:1003)*
```coq
Definition at_thin_ptr_pt (𝔄: syn_type) (pi: pointee_info) : ptr_type :=
  match 𝔄 with
  | exec_funₛ _ => PTFnPtr
  | join_handleₛ _ => PTRaw MKThin
  | _ => PTRef Immutable pi
  end.
```

**`syn_mty`** — its MiniRust type *(prophecy/syn_type.v:1036)*
```coq
Definition syn_mty (𝔄: syn_type) : mty := lm_mty (syn_meta 𝔄).
```

**`syn_ptr_type`** — the pointer type of a syntactic type of pointers: the argument of `ConstructWideOp` in the unsizing rules *(prophecy/syn_type.v:1040)*
```coq
Definition syn_ptr_type (𝔄: syn_type) : ptr_type :=
  match syn_mty 𝔄 with MPtr pt => pt | _ => PTRaw MKThin end.
```

**`syn_pbytes`** — its possible bytes: a cell (`pcellₛ`) has any bytes *(prophecy/syn_type.v:1046)*
```coq
Definition syn_pbytes (𝔄: syn_type) : pbytes := lm_pbytes (syn_meta 𝔄).
```

**`ty_meta`** — a semantic type's metadata, `ty_meta_eq : syn_meta 𝔄 = ty_meta ty` *(typing/type.v:738)*
```coq
ty_meta: layout_meta;
```

**`pctx_fat`** — the hole of a context is at a fat position: the root is, and the context is a tail path (`GPField L true lb K +[]`) *(typing/lpath.v:3672)*
```coq
Fixpoint pctx_fat {𝔅 𝔄} (K: pctx 𝔅 𝔄) (b: bool) : bool :=
  match K with
  | PHole => b
  | GPField _ u _ K la => u && hnilb la && pctx_fat K b
  | POpened _ _ _ K => pctx_fat K b
  | _ => false
  end.
```

**`pctx_hfat`** — the flag of the hole of a context: the root's along tail steps, a fat position in the body of a unique borrow and below an owned pointer (fat box nodes) *(typing/lpath.v:3698)*
```coq
Fixpoint pctx_hfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) (v: bool) : bool :=
  match K with
  | PHole => v
  | GPField _ u _ K la => pctx_hfat K (u && hnilb la && v)
  | PUniq _ K | GPOwn _ _ K => pctx_hfat K true
  | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PShr _ K | PResUniq _ K => pctx_hfat K false
  | POpened _ _ _ K => pctx_hfat K v
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_hfat K false
  end.
```

**`pctx_vfat`** — the hole of a context whose first step is the root pointer is at a fat position (`pctx_hfat` below the root owned pointer or unique borrow) *(typing/lpath.v:5669)*
```coq
Definition pctx_vfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | GPOwn _ _ K' => pctx_hfat K' true
  | PUniq _ K' => if pctx_holeb K' then false else pctx_hfat K' true
  | _ => false
  end.
```

**`pctx_hinv`** — the validity flag of the hole of a context: `true` in the payload of an enum, `false` in a field of a union, the pointee of a pointer and the referent of a unique borrow, the parent's otherwise *(typing/lpath.v:3713)*
```coq
Fixpoint pctx_hinv {𝔅 𝔄} (K: pctx 𝔅 𝔄) (iv: bool) : bool :=
  match K with
  | PHole => iv
  | PSum _ _ _ _ K => pctx_hinv K true
  | PUnionF _ _ _ _ _ K | PUniq _ K | GPOwn _ _ K | PShr _ K | PResUniq _ K => pctx_hinv K false
  | GPField _ _ _ K _ | POpened _ _ _ K | PConcatL K _ _ | PConcatR _ K _ | PElem _ K
  | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_hinv K iv
  end.
```

**`pctx_uniq_bor_ok`** — the leaves `type_borrow_place_instr` borrows: sized, an unsized whole referent of a unique borrow, or a leaf with a length on a tail path below the last pointer step (`pctx_ltail`) *(typing/place_puniq.v:2088)*
```coq
Definition pctx_uniq_bor_ok {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  (syn_sized 𝔅 || (if pctx_uend K is Some _ then true else false) ||
  (if syn_kind 𝔅 is MKThin then false else true) && pctx_ltail K) && pctx_uexcl K.
```

**`pctx_ltail`** — the hole is on a tail path below the last pointer step of a context, an owned pointer (the whole pointee included) or a unique borrow (a nonempty tail path), at any depth *(typing/place_puniq.v:1779)*
```coq
Fixpoint pctx_ltail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole | PShr _ _ | PResUniq _ _ => false
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_ltail K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_ltail K
  | GPOwn _ _ K => pctx_fat K true || pctx_ltail K
  | PUniq _ K => negb (pctx_holeb K) && pctx_fat K true || pctx_ltail K
  end.
```

**`pctx_shr_bor_ok`** — the leaves `type_share_place_instr` shares: sized, `pctx_no_shr K` and the holes of `pctx_uniq_bor_ok` without its exclusivity `pctx_uexcl`, or of a type with a length on a tail path or on right parts of split slices below the first shared reference (`pctx_stail`), or the whole pointee of a box below the first shared reference, of any kind other than `MKThin` (`pctx_sbox`) *(typing/place_fat.v:1219)*
```coq
Definition pctx_shr_bor_ok {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  syn_sized 𝔅 || pctx_no_shr K && ((if pctx_uend K is Some _ then true else false) ||
    (if syn_kind 𝔅 is MKThin then false else true) && pctx_ltail K) ||
  (if syn_kind 𝔅 is MKThin then false else true) && pctx_stail K ||
  (if syn_kind 𝔅 is MKThin then false else true) && pctx_sbox K.
```

### Conversions between types and place types

**`tctx_ty_to_vplace`** — `p ◁ᵥ ty` ⇔ `p ◁ₗ OfTy ty` (value to place view) *(typing/vplace.v:156)*
```coq
Lemma tctx_ty_to_vplace {𝔄} E L p (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ᵥ ty]
    +[p ◁ₗ OfTy ty]
    (λ post '-[a], post -[(a, [])]).
```

**`tctx_vplace_to_ty`** — … and back *(typing/vplace.v:169)*
```coq
Lemma tctx_vplace_to_ty {𝔄} E L p (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗ OfTy ty]
    +[p ◁ᵥ ty]
    (λ post '-[x], post -[x.1]).
```

**`tctx_own_to_oplace`** — a box value as an owned place *(typing/place_own.v:365)*
```coq
Lemma tctx_own_to_oplace {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ᵥ own_ty n ty]
    +[p ◁ₗown{n} OfTy ty]
    (λ post '-[a], post -[(a, [])]).
```

**`tctx_oplace_to_own`** — … and back *(typing/place_own.v:371)*
```coq
Lemma tctx_oplace_to_own {𝔄} E L p n (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗown{n} OfTy ty]
    +[p ◁ᵥ own_ty n ty]
    (λ post '-[x], post -[x.1]).
```

**`tctx_vplace_unfold_own`** — unfold a box into `OwnPtrLty` *(typing/vplace.v:182)*
```coq
Lemma tctx_vplace_unfold_own {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗ OfTy (own_ty n ty)]
    +[p ◁ₗown{n} OfTy ty]
    (λ post '-[x], post -[x]).
```

**`tctx_vplace_fold_own`** — fold it back *(typing/vplace.v:223)*
```coq
Lemma tctx_vplace_fold_own {𝔄} E L p n (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗown{n} OfTy ty]
    +[p ◁ₗ OfTy (own_ty n ty)]
    (λ post '-[x], post -[x]).
```

**`tctx_vplace_unfold_shr`** — unfold `&shr` into `ShrLty` *(typing/vplace.v:243)*
```coq
Lemma tctx_vplace_unfold_shr {𝔄} E L p κ (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗ OfTy (&shr{κ} ty)]
    +[p ◁ₗ ShrLty (OfTy ty) κ]
    (λ post '-[x], post -[x]).
```

**`tctx_vplace_fold_shr`** — fold it back *(typing/vplace.v:254)*
```coq
Lemma tctx_vplace_fold_shr {𝔄} E L p κ (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗ ShrLty (OfTy ty) κ]
    +[p ◁ₗ OfTy (&shr{κ} ty)]
    (λ post '-[x], post -[x]).
```

**`type_uniq_to_vplace_instr`** — unfold `&uniq` into `UniqLty` *(typing/vplace.v:315)*
```coq
Lemma type_uniq_to_vplace_instr {𝔄} E L I p κ (ty: type 𝔄) :
  typed_instr E L I
    +[p ◁ᵥ &uniq{κ} ty]
    Skip
    (λ _, +[p ◁ₗ UniqLty (OfTy ty) κ])
    (λ post '-[m], post -[(m, [])]).
```

**`tctx_vplace_to_uniq`** — fold it back (when not blocked) *(typing/vplace.v:328)*
```coq
Lemma tctx_vplace_to_uniq {𝔄} E L p κ (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗ UniqLty (OfTy ty) κ]
    +[p ◁ᵥ &uniq{κ} ty]
    (λ post '-[x], λ mask π, ∀ d g idx, post -[uniq_bor_set_meta x.1 d g idx] mask π).
```

### Changing a place type

**`type_opened_retype_moved_instr`** — a moved-out leaf in an opened node (below no unique borrow) retyped to a moved-out leaf of another type of the same syntactic type; the opened node keeps its folded type *(typing/place_opened.v:441)*
```coq
Lemma type_opened_retype_moved_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (ty ty' ty0: type 𝔅) κo κl :
  pctx_uend K = None →
  pctx_hnsl K →
  lctx_lft_alive E L (pctx_lft K) →
  lty_wf_to (pctx_pos K) (OpenedLty (Moved ty) ty0 κo κl) (OpenedLty (Moved ty') ty0 κo κl) →
  typed_ctx_instr E L I
    +[p ◁ₗ pctx_plug K (OpenedLty (Moved ty) ty0 κo κl)]
    (Seq Skip Skip)
    L
    I
    (const +[p ◁ₗ pctx_plug K (OpenedLty (Moved ty') ty0 κo κl)])
    (λ post '-[x], post -[x]).
```

### Read, move, write, memcpy

**`type_read_place_instr`** — copy out of any readable place (a leaf, or a struct or the slice place of an array as a whole, `lty_rleaf_comp`: in `Owned` mode or at the whole referent of a unique borrow, or in a view at any hole, through boxes, nested unique borrows and shared references, `lty_not_rsv`) *(typing/place_read.v:1973)*
```coq
Lemma type_read_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K}
    (lt: lty 𝔅) (ty: type 𝔅) κs :
  pctx_rleaf K lt ty κs →
  Copy ty →
  lctx_lft_alive E L (ty_lft ty) →
  lctx_lft_alive E L (pctx_lft K ⊓ κs) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (!ᶜ{(ty_mty ty)} (pctx_vexpr K p))
    (λ v, +[v ◁ᵥ ty; p ◁ₗ pctx_plug K lt])
    (λ post '-[x], post -[pctx_get K x.1; x]).
```

**`type_move_place_instr`** — move out of a leaf at a movable position (`PctxMovable K`: an owned path, or opened contents below unique borrows; leaves `Moved ty`); below an unfolded union whose field has the hole in its region, a value with cells only if the unions of the path have no valid sibling of the hole's field (`PctxMoveOk K`) *(typing/place_own.v:1119)*
```coq
Lemma type_move_place_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K}
    `{!PctxMovable K}
    `{!PctxMoveOk K} (ty: type 𝔅) :
  lctx_lft_alive E L (ty_lft ty) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy ty)]
    (!ᵐ{(ty_mty ty)} (pctx_vexpr K p))
    (λ v, +[v ◁ᵥ ty; p ◁ₗ pctx_plug K (Moved ty)])
    (λ post '-[x], post -[pctx_get K x.1; x]).
```

**`type_write_place_instr`** — write into a place: any place that owns its bytes, compound places included (strong update where owned) *(typing/place_write.v:728)*
```coq
Lemma type_write_place_instr {𝔅 𝔄 𝔅' 𝔄'} E L I p pb (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt: lty 𝔅) (ty': type 𝔅') (K': pctx 𝔅' 𝔄') f Φ :
  pctx_wty K lt ty' K' f →
  lty_wres E L lt Φ →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pb ◁ᵥ ty']
    (pctx_vexpr K p <-{(ty_mty ty')} pb)
    (λ _, +[p ◁ₗ pctx_plug K' (OfTy ty')])
    (λ post '-[x; b], λ mask π, Φ (pctx_get K x.1) π → ∀ fb, syn_sbytes b fb →
      post -[(pctx_bset K' (f x.1 b) 0 fb, x.2)] mask π).
```

**`type_memcpy_copy_place_instr`** — byte copy of a `Copy` value between places *(typing/place_memcpy.v:161)*
```coq
Lemma type_memcpy_copy_place_instr {𝔅d 𝔄d 𝔅 𝔄 𝔄d'} E L I pd ps (Kd: pctx 𝔅d 𝔄d)
    `{!PctxNoShr Kd} `{!PctxVRoot Kd} (ltd: lty 𝔅d) (Kd': pctx 𝔅 𝔄d') fd Φ
    (Ks: pctx 𝔅 𝔄) `{!PctxVRoot Ks} (lt: lty 𝔅) (ty: type 𝔅) κs :
  pctx_wty Kd ltd ty Kd' fd →
  lty_wres E L ltd Φ →
  lctx_lft_alive E L (pctx_lft Kd) →
  pctx_rleaf Ks lt ty κs →
  Copy ty →
  lctx_lft_alive E L (pctx_lft Ks ⊓ κs) →
  typed_instr E L I
    +[pd ◁ₗ pctx_plug Kd ltd; ps ◁ₗ pctx_plug Ks lt]
    (pctx_vexpr Kd pd <-ᵇ{(ty_mty ty)} pctx_vexpr Ks ps)
    (λ _, +[pd ◁ₗ pctx_plug Kd' (OfTy ty); ps ◁ₗ pctx_plug Ks lt])
    (λ post '-[xd; xs], λ mask π, Φ (pctx_get Kd xd.1) π →
      ∀ fb, syn_vfbytes_ok (pctx_get Ks xs.1) fb →
      post -[(pctx_bset Kd' (fd xd.1 (pctx_get Ks xs.1)) 0 fb, xd.2); xs] mask π).
```

**`type_memcpy_move_place_instr`** — byte move between places (the source at a movable position, as `type_move_place_instr`) *(typing/place_memcpy.v:270)*
```coq
Lemma type_memcpy_move_place_instr {𝔅d 𝔄d 𝔅 𝔄 𝔄d'} `{!Sized 𝔅} E L I pd ps (Kd: pctx 𝔅d 𝔄d)
    `{!PctxNoShr Kd} `{!PctxVRoot Kd} (ltd: lty 𝔅d) (Kd': pctx 𝔅 𝔄d') fd Φ
    (Ks: pctx 𝔅 𝔄) `{!PctxVRoot Ks} `{!PctxMovable Ks} `{!PctxMoveOk Ks} (ty: type 𝔅) :
  pctx_wty Kd ltd ty Kd' fd →
  lty_wres E L ltd Φ →
  lctx_lft_alive E L (pctx_lft Kd) →
  typed_instr E L I
    +[pd ◁ₗ pctx_plug Kd ltd; ps ◁ₗ pctx_plug Ks (OfTy ty)]
    (pctx_vexpr Kd pd <-ᵇ{(ty_mty ty)} pctx_vexpr Ks ps)
    (λ _, +[pd ◁ₗ pctx_plug Kd' (OfTy ty); ps ◁ₗ pctx_plug Ks (Moved ty)])
    (λ post '-[xd; xs], λ mask π, Φ (pctx_get Kd xd.1) π →
      ∀ fb, syn_vfbytes_ok (pctx_get Ks xs.1) fb →
      (∀ fb'', pctx_bget Ks (syn_bsize 𝔅) xs.1 = Some fb'' → fb = fb'') →
      post -[(pctx_bset Kd' (fd xd.1 (pctx_get Ks xs.1)) 0 fb, xd.2); xs] mask π).
```

### Share and borrow

**`type_share_place_instr`** — create `&shr` to a place: a sized leaf, a struct or the slice place of an array as a whole (`lty_shrok`, it becomes `ShrBlocked lt α`; in `Owned` mode or at the whole referent of a unique borrow; in a view at any hole, `pctx_vcsleaf`; after `lty_num_skips lt` steps), or, below no shared reference, an unsized whole referent of a unique borrow or a leaf with a length on a tail path below the last pointer step (the whole pointee of a box, root or nested, `&*b`), or a leaf with a length on a tail path or on right parts of split slices below the first shared reference (`&*r`, `&s.data`, `&(*r)[1..]` for `r: &[T]`, `s: &S`, root or stored), or the whole pointee of a box below the first shared reference (`&**b` for `b: &Box<[T]>` or `b: &Box<dyn Tr>`; `pctx_shr_bor_ok`); program `skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))` *(typing/place_fat.v:1585)*
```coq
Lemma type_share_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K}
    α (lt: lty 𝔅) (ty: type 𝔅) (lt': lty 𝔅) :
  pctx_shr_bor_ok K →
  pctx_sleaf E L K α lt ty lt' →
  lctx_lft_incl E L α (pctx_blft K) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (skips (lty_num_skips lt) (&ˢ (pctx_vptr K p))%E)
    (λ v, +[v ◁ᵥ &shr{α} ty; p ◁ₗ pctx_plug K lt'])
    (λ post '-[x], post -[(pctx_vloc K (lty_size lt) x.1, pctx_get K x.1); x]).
```

**`type_share_place_comp_instr`** — create `&shr` to a compound place as a whole below no shared reference and no resolved unique borrow (`lty_scomp`: sized, also with unique borrows with leaf referents, unfolded boxes and unfolded unions; a slice place or a struct with a slice-place tail at a fat position, with parts shared earlier): it becomes `ShrBlocked lt α`; the program is the pointer to the hole, after `lty_scnt lt` steps; the new reference is at a value `shr_comp_val` of the place (a shared value at a thin place, the value at a fat place) *(typing/place_share_comp.v:2766)*
```coq
Lemma type_share_place_comp_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt: lty 𝔅) α :
  lty_scomp E L α K lt →
  lctx_lft_incl E L α (pctx_blft K) →
  lctx_lft_alive E L (pctx_lft K ⊓ α) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
    (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
    (λ post '-[x], λ mask π, ∀ y,
      shr_comp_val (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) (pctx_get K x.1) y →
      post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
```

**`type_borrow_place_instr`** — create `&uniq` to a place (blocks it): a sized leaf, an unsized whole referent of a unique borrow, or a leaf with a length on a tail path below the last pointer step (the whole pointee of a box, root or nested, `&mut *b`, and the tails below it; `pctx_uniq_bor_ok`); program `&ᵘ (pctx_vptr K p)` *(typing/place_puniq.v:2188)*
```coq
Lemma type_borrow_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
    α (ty: type 𝔅) :
  pctx_uniq_bor_ok K →
  elctx_sat E L (ty_outlives_E ty α) →
  lctx_lft_incl E L α (pctx_blft K) →
  lctx_lft_alive E L (pctx_lft K ⊓ pctx_balv K α) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy ty)]
    (&ᵘ (pctx_vptr K p))
    (λ w, +[w ◁ᵥ &uniq{α} ty; p ◁ₗ pctx_plug K (UniqBlocked ty α)])
    (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ 𝔅),
      uniq_bor_current m1 = pctx_get K x.1 →
      post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
```

### Opened places below unique borrows

**`type_open_vplace_instr`** — open a subplace inside a referent: `OpenedLty lt ty κo κl`, the tokens `κl` (issued, `L ⇝ L'`) keep `κo ⊑ pctx_blft K` alive; `lt` may have blocked leaves; also the whole referent `OfTy ty` of the innermost unique borrow, any `ty` (also unsized): a compound body whose node holds the tokens *(typing/place_opened.v:287)*
```coq
Lemma type_open_vplace_instr {𝔅 𝔄} E L L' I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt: lty 𝔅) κo κl :
  match pctx_uend K with Some _ => lty_ofty lt = true | None => True end →
  pctx_hnsl K →
  lctx_lft_alive_count E L κo κl L' →
  lctx_lft_incl E L' κo (pctx_blft K) →
  lctx_lft_alive E L' (pctx_lft K) →
  lty_wf_to (pctx_pos K) lt (OpenedLty lt (lty_fold lt) κo κl) →
  typed_ctx_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (Seq Skip Skip)
    L'
    I
    (const +[p ◁ₗ pctx_plug K (OpenedLty lt (lty_fold lt) κo κl)])
    (λ post '-[x], post -[x]).
```

**`type_close_vplace_instr`** — close it again (`llctx_release`); blocked leaves in the contents stay blocked leaves of the enclosing body; an opened whole referent back to its leaf *(typing/place_opened.v:362)*
```coq
Lemma type_close_vplace_instr {𝔅 𝔄} E L L' I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt: lty 𝔅) ty κo κl :
  match pctx_uend K with Some _ => lty_ofty lt = true | None => True end →
  pctx_hnsl K →
  lty_fold lt = ty →
  llctx_release L κl L' →
  lctx_lft_alive E L (pctx_lft K) →
  lty_wf_to (pctx_pos K) (OpenedLty lt ty κo κl) lt →
  typed_ctx_instr E L I
    +[p ◁ₗ pctx_plug K (OpenedLty lt ty κo κl)]
    (Seq Skip Skip)
    L'
    I
    (const +[p ◁ₗ pctx_plug K lt])
    (λ post '-[x], post -[x]).
```

**`lctx_lft_alive_count_static`** — side condition of the open rules (`lctx_lft_alive_count E L κ κl L'`: issue open tokens `κl` keeping `κ` alive, `L ⇝ L'`): `static` needs no tokens *(typing/lft_contexts.v:428)*
```coq
Lemma lctx_lft_alive_count_static E L : lctx_lft_alive_count E L static [] L.
```

**`lctx_lft_alive_count_nil`** — the empty intersection needs no tokens *(typing/lft_contexts.v:499)*
```coq
Lemma lctx_lft_alive_count_nil E L : lctx_lft_alive_count E L (lft_intersect_list []) [] L.
```

**`lctx_lft_alive_count_intersect`** — an intersection: the tokens of both parts, issued in turn *(typing/lft_contexts.v:431)*
```coq
Lemma lctx_lft_alive_count_intersect E L L1 L2 κ1 κ2 κl1 κl2 :
  lctx_lft_alive_count E L κ1 κl1 L1 →
  lctx_lft_alive_count E L1 κ2 κl2 L2 →
  lctx_lft_alive_count E L (κ1 ⊓ κ2) (κl1 ++ κl2) L2.
```

**`lctx_lft_alive_count_cons`** — a cons of an intersection list: the tokens of the head and of the rest *(typing/lft_contexts.v:502)*
```coq
Lemma lctx_lft_alive_count_cons E L L1 L2 κ κs κl1 κl2 :
  lctx_lft_alive_count E L κ κl1 L1 →
  lctx_lft_alive_count E L1 (lft_intersect_list κs) κl2 L2 →
  lctx_lft_alive_count E L (lft_intersect_list (κ :: κs)) (κl1 ++ κl2) L2.
```

**`lctx_lft_alive_count_local`** — a local lifetime `κ ⊑ₗ{m} κs` of `L`: the tokens of its parents, then its count goes up by one *(typing/lft_contexts.v:440)*
```coq
Lemma lctx_lft_alive_count_local E L L1 L' i κ κs m κl :
  lctx_lft_alive_count E L (lft_intersect_list κs) κl L1 →
  L1 !! i = Some (κ ⊑ₗ{m} κs) →
  L' = <[i := κ ⊑ₗ{S m} κs]> L1 →
  lctx_lft_alive_count E L κ ((κ, κs) :: κl) L'.
```

**`lctx_lft_alive_count_local'`** — as `lctx_lft_alive_count_local`, with a lookup of `κ` in `L` first (for proof search, `solve_lctx_lft_alive_count`) *(typing/lft_contexts.v:508)*
```coq
Lemma lctx_lft_alive_count_local' E L L1 L' i j κ κs m n κl :
  L !! j = Some (κ ⊑ₗ{n} κs) →
  lctx_lft_alive_count E L (lft_intersect_list κs) κl L1 →
  L1 !! i = Some (κ ⊑ₗ{m} κs) →
  L' = <[i := κ ⊑ₗ{S m} κs]> L1 →
  lctx_lft_alive_count E L κ ((κ, κs) :: κl) L'.
```

**`lctx_lft_alive_count_incl`** — a lifetime included (`lctx_lft_incl`) in one kept alive by the tokens *(typing/lft_contexts.v:455)*
```coq
Lemma lctx_lft_alive_count_incl E L κ κ' κl L' :
  lctx_lft_incl E L κ κ' →
  lctx_lft_alive_count E L κ κl L' →
  lctx_lft_alive_count E L κ' κl L'.
```

**`llctx_release`** — side condition of the close rules: return the tokens `κl` (each count goes down by one) *(typing/lft_contexts.v:378)*
```coq
Inductive llctx_release : llctx → list lkey → llctx → Prop :=
| llctx_release_nil L : llctx_release L [] L
| llctx_release_cons L L' i κ κs n κl :
    L !! i = Some (κ ⊑ₗ{S n} κs) → llctx_release (<[i := κ ⊑ₗ{n} κs]> L) κl L' →
    llctx_release L ((κ, κs) :: κl) L'.
```

**`llctx_lookup_here`** — lookups in `L` for the side conditions above *(typing/lft_contexts.v:516)*
```coq
Lemma llctx_lookup_here (x: llctx_elt) L : (x :: L) !! 0 = Some x.
```

**`llctx_lookup_there`** *(typing/lft_contexts.v:518)*
```coq
Lemma llctx_lookup_there (x y: llctx_elt) L i :
  L !! i = Some y →
  (x :: L) !! S i = Some y.
```

**`pctx_gmovable`** — a sized leaf can be moved out of the hole (leaving `Moved`): no `&shr` or resolved-`&uniq` step, and every `&uniq` step followed deeper by an opened node before the hole, i.e. the hole is on an owned path or in opened contents below the innermost `&uniq` (`pctx_movable K := pctx_gmovable K true`; `PctxMovable K := pctx_movable K`, computed) *(typing/lpath.v:1308)*
```coq
Fixpoint pctx_gmovable {𝔅 𝔄} (K: pctx 𝔅 𝔄) (b: bool) : bool :=
  match K with
  | PHole => b
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
  | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_gmovable K b
  | PUniq _ K => pctx_gmovable K false
  | POpened _ _ _ K => pctx_gmovable K true
  | PShr _ _ | PResUniq _ _ => false
  end.
```

**`PctxMoveNoCell`** — the moves out of a leaf below an unfolded union whose field has the hole in its region (`pctx_xseen K`) are of values without cells (a value with cells is moved with the whole union); computed, true on paths without such a union step *(typing/place_own.v:306)*
```coq
Class PctxMoveNoCell {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  pctx_move_nocell : implb (pctx_xseen K) (syn_nocell 𝔅).
```

**`PctxMoveOk`** — the side condition of the moves: `PctxMoveNoCell K` or `PctxUExcl K` (the bytes of the hole are exclusive, the cells are moved out with the value); both solved by computation *(typing/place_own.v:319)*
```coq
Class PctxMoveOk {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  pctx_move_ok : PctxMoveNoCell K ∨ PctxUExcl K.
```

**`pctx_xseen`** — a field step of an unfolded union on the path has the hole in its region (no pointer step between them) *(typing/pctx_acc.v:1606)*
```coq
Fixpoint pctx_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => false
  | PUnionF _ _ _ _ _ K => pctx_in_region K || pctx_xseen K
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PElem _ K | PSliceAt _ _ _ K | PConcatL K _ _ | PConcatR _ K _
  | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K | PUniq _ K | PShr _ K | PResUniq _ K =>
      pctx_xseen K
  end.
```

**`pctx_owned_movable`** — an owned path is such a context (`type_move_place_instr`, `type_memcpy_move_place_instr`, `type_resolve_place_instr` take `PctxMovable K`) *(typing/place_own.v:290)*
```coq
Lemma pctx_owned_movable `{!typeG Σ} {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
  PctxOwnedPath K →
  PctxMovable K.
```

**`pctx_movable_equiv`** — at a well-formed sized leaf, `PctxMovable K` is exactly `PctxNoShr K ∧ lty_wf_to (pctx_pos K) (OfTy ty) (Moved ty)` *(typing/lty_wf.v:1256)*
```coq
Lemma pctx_movable_equiv {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) (ty: type 𝔅) :
  lty_wf_at (pctx_pos K) (OfTy ty) →
  PctxMovable K ↔ PctxNoShr K ∧ lty_wf_to (pctx_pos K) (OfTy ty) (Moved ty).
```

### Two-phase borrows

A two-phase borrow ([design_docs/two-phase-p-design.md]) is a reservation, the pointer to the place as a raw pointer (the place is unchanged, in any state), and an activation, the mutable borrow of `type_borrow_place_instr` at the reserved pointer, whose specification requires the pointer to be the pointer to the place at activation.

**`type_reserve_place_instr`** — the reservation: the pointer to the hole of `K` (at the positions of `type_borrow_place_instr`, with the same program) as a raw pointer of the metadata kind of the hole, at the address and the metadata of the hole; the place is unchanged, whatever its state at the hole (not a slice node) *(typing/place_raw.v:52)*
```coq
Lemma type_reserve_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
    (lt: lty 𝔅) :
  pctx_uniq_bor_ok K →
  ¬ lty_snode lt →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (&ᵘ (pctx_vptr K p))
    (λ w, +[w ◁ᵥ rptr_ty (syn_kind 𝔅); p ◁ₗ pctx_plug K lt])
    (λ post '-[x], λ mask π,
      post -[(pctx_vloc K (syn_bsize 𝔅) x.1, syn_pmeta (pctx_get K x.1)); x] mask π).
```

**`type_activate_place_instr`** — the activation: `type_borrow_place_instr` with the pointer taken from the reservation `w`; the specification requires `w` to be the pointer to the hole at the value of the place *(typing/place_raw.v:121)*
```coq
Lemma type_activate_place_instr {𝔅 𝔄} E L I p w (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
    α (ty: type 𝔅) :
  pctx_uniq_bor_ok K →
  elctx_sat E L (ty_outlives_E ty α) →
  lctx_lft_incl E L α (pctx_blft K) →
  lctx_lft_alive E L (pctx_lft K ⊓ pctx_balv K α) →
  typed_instr E L I
    +[w ◁ᵥ rptr_ty (syn_kind 𝔅); p ◁ₗ pctx_plug K (OfTy ty)]
    (&ᵘ w)
    (λ w', +[w' ◁ᵥ &uniq{α} ty; p ◁ₗ pctx_plug K (UniqBlocked ty α)])
    (λ post '-[a; x], λ mask π,
      a = (pctx_vloc K (lty_size (OfTy ty)) x.1, syn_pmeta (pctx_get K x.1)) ∧
      ∀ m1: ~~ (uniq_borₛ 𝔅), uniq_bor_current m1 = pctx_get K x.1 →
        post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
```

**`tctx_shr_to_rptr`** — a shared reference is a raw pointer to its referent (a reservation of a projection inside a shared-blocked leaf: a shared reborrow of the projection, `type_share_proj_instr`, cast to a raw pointer) *(typing/place_raw.v:164)*
```coq
Lemma tctx_shr_to_rptr {𝔄} p κ (ty: type 𝔄) E L :
  tctx_incl E L
    +[p ◁ᵥ &shr{κ} ty]
    +[p ◁ᵥ rptr_ty (syn_kind 𝔄)]
    (λ post '-[r], post -[(r.1, syn_pmeta r.2)]).
```

### Unblocking

Giving back a shared-blocked or drop-blocked place after its lifetime.

**`unblock_tctx_vplace_shr_deep`** — unblock a shared-blocked place `ShrBlocked lt α` after `α` to `lt`, at the same value, in either mode (also the whole referent of a unique borrow) *(typing/place_share_comp.v:3570)*
```coq
Lemma unblock_tctx_vplace_shr_deep {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt: lty 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  lctx_lft_alive E L (pctx_lft K) →
  unblock_tctx E L α T T' f →
  unblock_tctx E L α
    (p ◁ₗ pctx_plug K (ShrBlocked lt α) +:: T)
    (p ◁ₗ pctx_plug K lt +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
```

**`unblock_tctx_vplace_comp`** — unblock the parts shared-blocked at `α` of a place after `α`, at once (`lty_cunblk`): on an owned path (`pctx_owned K`, e.g. `K = POwn n K'`), or below a unique borrow (strictly inside its referent, or the whole referent), then with at least one part given back (`lty_num_receipts`, its receipt pays for the access) *(typing/place_share_comp.v:3464)*
```coq
Lemma unblock_tctx_vplace_comp {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  lty_cunblk α 𝔅 lt lt' →
  pctx_owned K ∨
    (pctx_ulfts K ≠ [] ∧ (syn_sized 𝔅 ∨ pctx_hnsl K) ∧ (lty_is_cpd lt ∧ lty_is_cpd lt') ∧
    lty_num_receipts lt' 1 0 < lty_num_receipts lt 1 0 ∧ lctx_lft_alive E L (pctx_lft K)) →
  unblock_tctx E L α T T' f →
  unblock_tctx E L α
    (p ◁ₗ pctx_plug K lt +:: T)
    (p ◁ₗ pctx_plug K lt' +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
```

**`lty_cunblk`** — the compound unblock at `α`: `ShrBlocked lt α` to `lt`, the rest unchanged (through structs, boxes, enums at any variant whose components' receipts do not depend on the depth, `cunblk_sumany`, and the slice nodes, `slty_cunblk`: arrays, concatenations and uniform slices `SliceLty lt` of elements without opened nodes, `scunblk_slice`) *(typing/place_share_comp.v:2849)*
```coq
Inductive lty_cunblk (α: lft) : ∀ 𝔄, lty 𝔄 → lty 𝔄 → Prop :=
| cunblk_shr {𝔄} (lt: lty 𝔄) : lty_ushrin lt → lty_cunblk α 𝔄 (ShrBlocked lt α) lt
| cunblk_leaf {𝔄} (lt: lty 𝔄) : lty_leafb lt = true → lty_cunblk α 𝔄 lt lt
| cunblk_struct {𝔄l} (Ly: struct_layout) (lts lts': hlist lty 𝔄l) :
    ltys_cunblk α 𝔄l lts lts' →
    lty_cunblk α _ (GStructLty Ly false lts) (GStructLty Ly false lts')
| cunblk_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (lt lt': lty (sliceₛ 𝔄)) :
    slty_cunblk α _ lt lt' → lty_cunblk α _ (AsSliceLty n ty lt) (AsSliceLty n ty lt')
| cunblk_own {𝔄} n (lt lt': lty 𝔄) :
    lty_cunblk α 𝔄 lt lt' → lty_cunblk α _ (OwnPtrLty n lt) (OwnPtrLty n lt')
(* An enum at any variant, whose components' receipts do not depend on the depth (they have
   no unique-blocked leaves): the receipts of the enum are the maximum over its variants. *)
| cunblk_sumany {𝔄l} (EL: enum_layout) (lts lts': hlist lty 𝔄l) :
    HForall (λ _ lt, ∀ e mm, lty_num_receipts lt (S e) mm = lty_num_receipts lt 1 0) lts →
    ltys_cunblk α 𝔄l lts lts' → lty_cunblk α _ (SumAnyLty EL lts) (SumAnyLty EL lts')
with ltys_cunblk (α: lft) : ∀ 𝔄l, hlist lty 𝔄l → hlist lty 𝔄l → Prop :=
| cunblks_nil : ltys_cunblk α [] +[] +[]
| cunblks_cons {𝔄 𝔄l} (lt lt': lty 𝔄) (lts lts': hlist lty 𝔄l) :
    lty_cunblk α 𝔄 lt lt' → ltys_cunblk α 𝔄l lts lts' →
    ltys_cunblk α (𝔄 :: 𝔄l) (lt +:: lts) (lt' +:: lts')
with slty_cunblk (α: lft) : ∀ 𝔄, lty 𝔄 → lty 𝔄 → Prop :=
| scunblk_array {𝔄} n (lt lt': lty 𝔄) :
    lty_cunblk α 𝔄 lt lt' → slty_cunblk α _ (ArrayLty n lt) (ArrayLty n lt')
| scunblk_concat {𝔄} (l r l' r': lty (sliceₛ 𝔄)) px :
    slty_cunblk α _ l l' → slty_cunblk α _ r r' →
    slty_cunblk α _ (ConcatLty l r px) (ConcatLty l' r' px)
| scunblk_slice {𝔄} (lt lt': lty 𝔄) :
    lty_colok false lt = true → lty_colok false lt' = true →
    lty_cunblk α 𝔄 lt lt' → slty_cunblk α _ (SliceLty lt) (SliceLty lt').
```

**`unblock_tctx_vplace_slice_comp`** — the same at a slice-typed hole below a unique borrow (e.g. the whole referent of `&mut [T]`, `pctx_hnsl K`): the slice nodes unblocked by `slty_cunblk` (a uniform slice whose column is shared, `scunblk_slice`), at least one part given back *(typing/place_share_comp.v:3484)*
```coq
Lemma unblock_tctx_vplace_slice_comp {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt lt': lty (sliceₛ 𝔅)) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  slty_cunblk α _ lt lt' →
  pctx_ulfts K ≠ [] →
  pctx_hnsl K →
  lty_num_receipts lt' 1 0 < lty_num_receipts lt 1 0 →
  lctx_lft_alive E L (pctx_lft K) →
  unblock_tctx E L α T T' f →
  unblock_tctx E L α
    (p ◁ₗ pctx_plug K lt +:: T)
    (p ◁ₗ pctx_plug K lt' +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
```

**`unblock_tctx_oplace_slice_comp`** — the same on an owned path (`PctxOwnedPath K`, e.g. a `Box<[T]>` value, no unique borrow above), at a slice-typed hole (`pctx_hnsl K`): the slice nodes unblocked by `slty_cunblk` are given back; no receipt is needed *(typing/slice_share_own.v:18)*
```coq
Lemma unblock_tctx_oplace_slice_comp {𝔅 𝔄 𝔄l 𝔄l'} p n α (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K}
    (lt lt': lty (sliceₛ 𝔅)) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  slty_cunblk α _ lt lt' →
  pctx_hnsl K →
  unblock_tctx E L α T T' f →
  unblock_tctx E L α
    (p ◁ₗown{n} pctx_plug K lt +:: T)
    (p ◁ₗown{n} pctx_plug K lt' +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
```

**`unblock_tctx_oplace_drop`** — when `α` ends, a drop-blocked leaf `DropBlocked ty α` of a place rooted at an owned location becomes `Moved ty`, at the same value (its cells dropped); the unions of the path have no valid sibling of the hole's field (`PctxUExcl K`, as `unblock_tctx_oplace`) *(typing/place_own.v:940)*
```coq
Lemma unblock_tctx_oplace_drop {𝔅 𝔄 𝔄l 𝔄l'} p n α (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} `{!PctxUExcl K}
    (ty: type 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  unblock_tctx E L α T T' f →
  unblock_tctx E L α
    (p ◁ₗown{n} pctx_plug K (DropBlocked ty α) +:: T)
    (p ◁ₗown{n} pctx_plug K (Moved ty) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
```

**`unblock_tctx_oplace_sumany`** — unblock the leaves of an enum at any variant: by an unblocking of the sum place at each variant (e.g. `unblock_tctx_oplace` at the payload); the relation is a case on the variant; the receipts of the variant that holds the most pay *(typing/place_sum_any.v:923)*
```coq
Lemma unblock_tctx_oplace_sumany {EL 𝔄l 𝔄 𝔄l1 𝔄l1'} p n α (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxOwnedPath K} (lts lts': hlist lty 𝔄l) (T: tctx 𝔄l1) (T': tctx 𝔄l1') E L f fs :
  sumany_tyl lts' = sumany_tyl lts →
  lty_wf_to (pctx_pos (POwn n K)) (SumAnyLty EL lts) (SumAnyLty EL lts') →
  (∀ j e mm, lty_num_receipts (SumAnyLty EL lts') e mm + lty_num_receipts (lts +!! j) e mm ≤
    lty_num_receipts (SumAnyLty EL lts) e mm + lty_num_receipts (lts' +!! j) e mm) →
  (∀ j, unblock_tctx E L α +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))]
    +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts' +!! j))] (fs j)) →
  unblock_tctx E L α T T' f →
  unblock_tctx E L α
    (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts) +:: T)
    (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts') +:: T')
    (λ π '(x -:: xl) '(x' -:: xl'),
      (let 'xinj j _ := to_xsum (pctx_get K x.1.2) in fs j π -[x] -[x']) ∧ f π xl xl').
```

### Resolve

**`type_resolve_place_instr`** — resolve a place (prophecies of the `&uniq`s it holds) at the hole: at any position a leaf can be moved out of (`PctxMovable K`: an owned path, or the contents of an opened node below the innermost `&uniq`), by `lty_res`, in one more step than `lty_res` (the access); a resolved place can be overwritten (`pctx_wty`) *(typing/place_res_rslv.v:853)*
```coq
Lemma type_resolve_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxMovable K}
    (lt lt': lty 𝔅) k Φ e :
  lty_res E L lt lt' k Φ →
  (lty_snode lt → pctx_hnsl K) →
  lty_wf_to (pctx_pos K) lt lt' →
  place_resolve.skipn (S k) = e →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    e
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[x], λ mask π, Φ (pctx_get K x.1) x.2 (pctx_vpath K) π → post -[x] mask π).
```

**`type_resolve_vroot_instr`** — resolve the root of a place rooted at a value (a `&uniq` value, `vroot_res`) *(typing/place_res_rslv.v:813)*
```coq
Lemma type_resolve_vroot_instr {𝔅} E L I p (lt lt': lty 𝔅) k Φ e :
  vroot_res E L lt lt' k Φ →
  lty_wf_to wpos_top lt lt' →
  place_resolve.skipn k = e →
  typed_instr E L I
    +[p ◁ₗ lt]
    e
    (const +[p ◁ₗ lt'])
    (λ post '-[x], λ mask π, Φ x.1 x.2 π → post -[x] mask π).
```

**`lty_res_ofty`** — a leaf is resolved by `resolve_keep` of its type: it becomes `OfRes ty` in one step *(typing/place_res_rslv.v:147)*
```coq
Lemma lty_res_ofty {𝔄} `{!Sized 𝔄} E L (ty: type 𝔄) Φ :
  resolve_keep E L ty Φ →
  lty_res E L (OfTy ty) (OfRes ty) 1 (λ x _ _, Φ x).
```

**`lty_res_struct`** — a struct place is resolved fieldwise (`fields_res`), each field at its path *(typing/place_res_rslv.v:267)*
```coq
Lemma lty_res_struct {𝔄l} E L Lay (lts lts': hlist lty 𝔄l) k Φl :
  fields_res E L lts lts' k Φl →
  lty_res E L (StructLty Lay lts) (StructLty Lay lts') k
    (λ x ζm q π, fields_res_pred Φl x ζm q 0 π).
```

**`fields_res`** — the fieldwise resolution of a struct place: the steps add up *(typing/place_res_rslv.v:166)*
```coq
Inductive fields_res (E: elctx) (L: llctx) : ∀ {𝔄l}, hlist lty 𝔄l → hlist lty 𝔄l → nat →
    hlist (λ 𝔄, ~~𝔄 → blk_map → lpath → proph_asn → Prop) 𝔄l → Prop :=
| fields_res_nil : fields_res E L +[] +[] 0 +[]
| fields_res_cons {𝔄 𝔄l} (lt lt': lty 𝔄) (lts lts': hlist lty 𝔄l) k ks Φ Φl :
    lty_res E L lt lt' k Φ → fields_res E L lts lts' ks Φl →
    fields_res E L (lt +:: lts) (lt' +:: lts') (k + ks) (Φ +:: Φl).
```

**`fields_res_pred`** — the property learnt from a fieldwise resolution: field `j` at the path `fcode j ++ q` *(typing/place_res_rslv.v:174)*
```coq
Fixpoint fields_res_pred {𝔄l} (Φl: hlist (λ 𝔄, ~~𝔄 → blk_map → lpath → proph_asn → Prop) 𝔄l) :
    plist (~~) 𝔄l → blk_map → lpath → nat → proph_asn → Prop :=
  match Φl with
  | +[] => λ _ _ _ _ _, True
  | Φ +:: Φl' => λ xs ζm q j π, Φ (phd xs) ζm (fcode j ++ q) π ∧ fields_res_pred Φl' (ptl xs) ζm q (S j) π
  end.
```

**`lty_res_uniq_leaf`** — an unfolded unique borrow of a leaf becomes a resolved unique borrow; its final value is its current value *(typing/place_res_rslv.v:637)*
```coq
Lemma lty_res_uniq_leaf {𝔄} E L κ (ty: type 𝔄) :
  lctx_lft_alive E L κ →
  lty_res E L (UniqLty (OfTy ty) κ) (ResUniqLty (OfTy ty) κ) 1 (λ x _ _ π,
    (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 = vπ (uniq_bor_current x) π).
```

**`lty_res_uniq_shr`** — the same for a unique borrow of a shared reference viewed as `lt` *(typing/place_res_rslv.v:661)*
```coq
Lemma lty_res_uniq_shr {𝔄} E L κ κ' (lt: lty 𝔄) :
  lctx_lft_alive E L κ →
  lty_res E L (UniqLty (ShrLty lt κ') κ) (ResUniqLty (ShrLty lt κ') κ) 1 (λ x _ _ π,
    (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 = vπ (uniq_bor_current x) π).
```

**`lty_res_uniq_cpd`** — an unfolded unique borrow of a compound referent: the final value is the denotation of the referent *(typing/place_res_rslv.v:685)*
```coq
Lemma lty_res_uniq_cpd {𝔄} E L κ (lt: lty 𝔄) :
  lctx_lft_alive E L κ →
  lctx_lft_alive E L (lty_sbl lt) →
  lty_is_cpd lt →
  lty_no_opened lt = true →
  lty_res E L (UniqLty lt κ) (ResUniqLty lt κ) 1 (λ x ζm q π,
    (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
      prfn_den (lty_rfn lt (uniq_bor_current x) ζm (false :: q)) π).
```

**`lty_res_impl`** — weaken the learnt property *(typing/place_res_rslv.v:135)*
```coq
Lemma lty_res_impl {𝔄} E L (lt lt': lty 𝔄) k Φ Φ' :
  lty_res E L lt lt' k Φ →
  (∀ x ζm q π, Φ x ζm q π → Φ' x ζm q π) →
  lty_res E L lt lt' k Φ'.
```

**`vroot_res_uniq_leaf`** — the root of a place rooted at a `&uniq` value of a leaf *(typing/place_res_rslv.v:747)*
```coq
Lemma vroot_res_uniq_leaf {𝔄} `{!Sized 𝔄} E L κ (ty: type 𝔄) :
  lctx_lft_alive E L κ →
  vroot_res E L (UniqLty (OfTy ty) κ) (ResUniqLty (OfTy ty) κ) 1 (λ x _ π,
    (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 = vπ (uniq_bor_current x) π).
```

**`vroot_res_uniq_shr`** — the same for a `&uniq` of a shared reference *(typing/place_res_rslv.v:761)*
```coq
Lemma vroot_res_uniq_shr {𝔄} E L κ κ' (lt: lty 𝔄) :
  lctx_lft_alive E L κ →
  vroot_res E L (UniqLty (ShrLty lt κ') κ) (ResUniqLty (ShrLty lt κ') κ) 1 (λ x _ π,
    (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 = vπ (uniq_bor_current x) π).
```

**`vroot_res_uniq_cpd`** — the same for a compound referent *(typing/place_res_rslv.v:775)*
```coq
Lemma vroot_res_uniq_cpd {𝔄} `{!Sized 𝔄} E L κ (lt: lty 𝔄) :
  lctx_lft_alive E L κ →
  lctx_lft_alive E L (lty_sbl lt) →
  lty_is_cpd lt →
  lty_no_opened lt = true →
  vroot_res E L (UniqLty lt κ) (ResUniqLty lt κ) 1 (λ x ζm π,
    (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
      prfn_den (lty_rfn lt (uniq_bor_current x) ζm []) π).
```

**`lty_resolve_slice`** — a slice place of folded elements is resolved elementwise *(typing/place_resolve.v:784)*
```coq
Lemma lty_resolve_slice {𝔅} `{!Sized 𝔅} E L (ty: type 𝔅) Φ :
  resolve E L ty Φ →
  lty_resolve E L (SliceLty (OfTy ty)) (λ xs π, Forall (λ x, Φ x π) xs).
```

**`lty_resolve_array`** — an array place (`ArrayLty`) is resolved elementwise *(typing/place_resolve.v:2194)*
```coq
Lemma lty_resolve_array {𝔄} E L n (lt: lty 𝔄) Φ :
  lty_resolve E L lt Φ →
  lty_resolve E L (ArrayLty n lt) (λ xs π, Forall (λ x, Φ x π) xs).
```

**`lty_resolve_concat`** — a split slice place is resolved by its parts (slice place types, `lty_rsshape`) *(typing/place_resolve.v:2202)*
```coq
Lemma lty_resolve_concat {𝔄} E L (lt1 lt2: lty (sliceₛ 𝔄)) px Φ1 Φ2 :
  lty_rsshape lt1 →
  lty_rsshape lt2 →
  lty_resolve E L lt1 Φ1 →
  lty_resolve E L lt2 Φ2 →
  lty_resolve E L (ConcatLty lt1 lt2 px) (λ xs π,
    Φ1 (take (px_len px (length xs)) xs) π ∧ Φ2 (drop (px_len px (length xs)) xs) π).
```

**`lty_resolve_struct`** — a struct place, also with an unsized tail, is resolved fieldwise *(typing/place_resolve.v:2171)*
```coq
Lemma lty_resolve_struct {𝔄l} E L Lay u (lts: hlist lty 𝔄l) Φl :
  HForall_1 (λ _ lt Φ, lty_resolve E L lt Φ) lts Φl →
  lty_resolve E L (GStructLty Lay u lts) (λ x π, fields_rslv_pred Φl x π).
```

**`lty_resolve_own`** — a box node is resolved by its pointee (at a fat position) *(typing/place_resolve.v:2186)*
```coq
Lemma lty_resolve_own {𝔄} E L n (lt: lty 𝔄) Φ :
  lty_resolve E L lt Φ →
  lty_resolve E L (OwnPtrLty n lt) (λ x π, Φ x.2 π).
```

**the same rules for `lty_rslv` (the properties may depend on the blocking map and the path); those of `lty_resolve` are their instances**
```coq
Lemma lty_rslv_array {𝔄} E L n (lt: lty 𝔄) Φ :
  lty_rslv E L lt Φ →
  lty_rslv E L (ArrayLty n lt) (λ xs ζm q π, ∀ j x, xs !! j = Some x → Φ x ζm (fcode j ++ q) π).
Lemma lty_rslv_concat {𝔄} E L (lt1 lt2: lty (sliceₛ 𝔄)) px Φ1 Φ2 :
  lty_rsshape lt1 →
  lty_rsshape lt2 →
  lty_rslv E L lt1 Φ1 →
  lty_rslv E L lt2 Φ2 →
  lty_rslv E L (ConcatLty lt1 lt2 px) (λ xs ζm q π,
    Φ1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q) π
      ∧ Φ2 (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q) π).
Lemma lty_rslv_asslice {𝔄} E L n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) Φ :
  lty_rsshape lt →
  lty_rslv E L lt Φ →
  lty_rslv E L (AsSliceLty n ty lt) (λ xs ζm q π, Φ (array_to_list xs) ζm (fcode 0 ++ q) π).
Lemma lty_rslv_struct {𝔄l} E L Lay u (lts: hlist lty 𝔄l) Φl :
  HForall_1 (λ _ lt Φ, lty_rslv E L lt Φ) lts Φl →
  lty_rslv E L (GStructLty Lay u lts) (λ x ζm q π, fields_rslv_pred' Φl x ζm q 0 π).
Lemma lty_rslv_own {𝔄} E L n (lt: lty 𝔄) Φ :
  lty_rslv E L lt Φ →
  lty_rslv E L (OwnPtrLty n lt) (λ x ζm q π, Φ x.2 ζm (false :: q) π).
```

**`tctx_drop_vplace_uniq`** — give up a unique-borrow place, no step (blocked or prophecy-independent leaves): the final value is the denotation of the referent (`prfn_den`) *(typing/place_resolve.v:174)*
```coq
Lemma tctx_drop_vplace_uniq {𝔄} E L p κ (lt: lty 𝔄) :
  lctx_lft_alive E L κ →
  lty_no_opened lt = true →
  lty_blk_plain lt →
  tctx_incl E L
    +[p ◁ₗ UniqLty lt κ]
    +[]
    (λ post '-[x], λ mask π,
      uniq_bor_future x.1 π = prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π →
      post -[] mask π).
```

**`type_giveup_vplace_uniq_instr`** — give up a unique-borrow place in a step (any referent with no opened node, `lty_no_opened`, blocked whole referents included; partial resolution): the final value is the denotation of the referent *(typing/place_res_rslv.v:1007)*
```coq
Lemma type_giveup_vplace_uniq_instr {𝔄} E L I p κ (lt: lty 𝔄) :
  lctx_lft_alive E L κ →
  lctx_lft_alive E L (lty_sbl lt) →
  lty_no_opened lt = true →
  typed_instr E L I
    +[p ◁ₗ UniqLty lt κ]
    (Skip;; #☠)%E
    (λ _, +[])
    (λ post '-[x], λ mask π,
      uniq_bor_future x.1 π = prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π →
      post -[] mask π).
```

### Basic drops

**`type_drop_oplace_instr`** — drop an owned place *(typing/place_resolve.v:2283)*
```coq
Lemma type_drop_oplace_instr {𝔄} E L I p n (nz: Z) {az: Z} (lt: lty 𝔄) Φ :
  lty_freeb lt = true →
  n = lty_size lt →
  nz = Z.of_nat n →
  az = Z.of_nat (lty_align lt) →
  lty_resolve E L lt Φ →
  typed_instr E L I
    +[p ◁ₗown{n} lt]
    (drop_boxes lt p #☠;; new_delete.delete [ #nz; #az; p])%E
    (λ _, +[])
    (λ post '-[x], λ mask π, Φ x.1.2 π → post -[] mask π).
```

**`type_uninit_oplace_instr`** — forget the contents of an owned place *(typing/place_resolve.v:1803)*
```coq
Lemma type_uninit_oplace_instr {𝔄} E L I p n (lt: lty 𝔄) Φ :
  lty_freeb lt = true →
  n = lty_size lt →
  lty_resolve E L lt Φ →
  typed_instr E L I
    +[p ◁ₗown{n} lt]
    (drop_boxes lt p #☠;; Skip)%E
    (λ _, +[p ◁ₗown{n} OfTy (↯{lty_align lt} n)])
    (λ post '-[x], λ mask π, Φ x.1.2 π →
      ∀ bs, length bs = n → post -[(((x.1.1.1, inr <$> bs), ()), [])] mask π).
```

**`type_drop_oplace_fat_instr`** — drop an owned place of an unsized type (a slice place, a trait object, a struct with an unsized tail): its block at the size computed from the metadata of the root pointer (`root_size_expr`, MiniRust's `ComputeSize`) (nested-box-slice-places.md, N5 (a)) *(typing/place_resolve.v:1784)*
```coq
Lemma type_drop_oplace_fat_instr {𝔄} E L I p n (lt: lty 𝔄) Φ :
  syn_kind 𝔄 ≠ MKThin →
  lty_mfreeb lt = true →
  lty_resolve E L lt Φ →
  typed_instr E L I
    +[p ◁ₗown{n} lt]
    (drop_boxes lt (shr_root_expr 𝔄 p) (UnOp MetaOp p);;
      new_delete.delete [root_size_expr 𝔄 p; root_align_expr 𝔄 p; shr_root_expr 𝔄 p])%E
    (λ _, +[])
    (λ post '-[x], λ mask π, Φ x.1.2 π → post -[] mask π).
```

**`type_drop_oplace_fat_deep_instr`** — the same, resolving nested unique borrows (`lty_rslv`) *(typing/place_resolve.v:2266)*
```coq
Lemma type_drop_oplace_fat_deep_instr {𝔄} E L I p n (lt: lty 𝔄) Φ :
  syn_kind 𝔄 ≠ MKThin →
  lty_mfreeb lt = true →
  lty_rslv E L lt Φ →
  typed_instr E L I
    +[p ◁ₗown{n} lt]
    (drop_boxes lt (shr_root_expr 𝔄 p) (UnOp MetaOp p);;
      new_delete.delete [root_size_expr 𝔄 p; root_align_expr 𝔄 p; shr_root_expr 𝔄 p])%E
    (λ _, +[])
    (λ post '-[x], λ mask π, Φ x.1.2 x.2 [] π → post -[] mask π).
```

**`lty_mfreeb`** — the memory of a place at a position of given metadata is owned (slice place types and struct tails included; the children at static positions `lty_freeb`) *(typing/place_resolve.v:295)*
```coq
Fixpoint lty_mfreeb {𝔄} (lt: lty 𝔄) : bool :=
  match lt with
  | @OfTy _ _ 𝔄' _ | @MaybeMoved _ _ 𝔄' _ _ => syn_vsized 𝔄'
  | OwnPtrLty _ _ | UniqLty _ _ | ShrLty _ _ | OfRes _ | ResUniqLty _ _ | Moved _ => true
  | @GStructLty _ _ 𝔄l _ u lts =>
      (if u then default true (syn_vsized <$> last 𝔄l) else true) &&
      (fix go {𝔅l} (lts: hlist lty 𝔅l) : bool :=
        match lts with
        | +[] => true
        | lt +:: lts' =>
            (if u && hnilb lts' then lty_mfreeb lt else lty_sized lt && lty_mfreeb lt) && go lts'
        end) _ lts
  | SumLty _ _ _ lt' => lty_sized lt' && lty_mfreeb lt'
  | ArrayLty _ lt' => lty_sized lt' && lty_mfreeb lt'
  (* The elements are folded first ([design_docs/slice-unfold-d8-design.md] §7.3, E9). *)
  | SliceLty lt' => lty_ofty lt'
  (* Not supported: a split at [EndLength] is joined before its memory is freed. *)
  | ConcatLty lt1 lt2 px => negb (px_end px) && lty_mfreeb lt1 && lty_mfreeb lt2
  | AsSliceLty _ _ lt' => lty_mfreeb lt'
  (* Not supported: an unfolded union is folded back before its memory is freed. *)
  | UnionLty _ _ _ => false
  | UniqBlocked _ _ | ShrBlocked _ _ | DropBlocked _ _ => false
  (* Only below unique borrows. *)
  | OpenedLty _ _ _ _ => false
  (* Not supported: a part seen as an array is seen as a slice part before its memory is
     freed. *)
  | AsArrayLty _ _ _ _ => false
  (* Not supported: an enum at any variant is freed after a case on its variant or after its
     elaborated drop. *)
  | SumAnyLty _ _ => false
  (* Not supported: a focused slice place is unfocused before its memory is freed. *)
  | SliceAtLty _ _ _ => false
  end.
```

**`lty_freeb`** — the memory of a sized place is owned (the premise of the drop rules of sized places) *(typing/place_resolve.v:329)*
```coq
Definition lty_freeb {𝔄} (lt: lty 𝔄) : bool := lty_sized lt && lty_mfreeb lt.
```

**`own_freeb`** — the pointee of a box node is freed with the place: its memory is owned and, for a sized pointee, the block has its size *(typing/place_resolve.v:350)*
```coq
Definition own_freeb {𝔄} (n: nat) (lt: lty 𝔄) : bool :=
  lty_mfreeb lt && (if lty_sized lt then bool_decide (n = lty_size lt) else true).
```

**`size_expr`** — the size of the pointee of a pointer in memory: static, or `SizeOfOp` (`lm_strategy`) of the loaded metadata (the length of a slice, or the vtable of a trait object) *(typing/place_resolve.v:809)*
```coq
Definition size_expr (𝔄: syn_type) (e: expr) : expr :=
  if syn_sized 𝔄 then #(syn_bsize 𝔄)
  else UnOp (SizeOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e)).
```

**`align_expr`** — the alignment of the pointee of a pointer in memory: static, or `AlignOfOp` (`lm_strategy`) of the loaded metadata (the vtable of a trait object) *(typing/place_resolve.v:820)*
```coq
Definition align_expr (𝔄: syn_type) (e: expr) : expr :=
  if syn_sized 𝔄 then #(syn_align 𝔄)
  else UnOp (AlignOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e)).
```

**`meta_expr`** — the metadata of a pointer in memory (`MetaOp` of the loaded pointer) *(typing/place_resolve.v:864)*
```coq
Definition meta_expr (𝔄: syn_type) (e: expr) : expr :=
  UnOp MetaOp (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e).
```

**`tail_offset`** — the offset of an unsized tail of a trait-object kind: `tail_offset_of_align` at the alignment computed from the metadata of the place (`pe_align`) *(typing/place_expr.v:165)* [(MiniRust link, expressions.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md?plain=1#L271-L299)
```coq
Definition tail_offset (hend: nat) (ls: lay_strategy) (d: expr) : expr :=
  tail_offset_of_align hend (pe_align ls d).
```

**`tail_offset_of_align`** — MiniRust's `tail_offset`: the end of the head rounded up to an alignment computed at run time, by integer operations on `usize` *(typing/place_expr.v:156)* [(MiniRust link, types.md)](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/types.md?plain=1#L209-L214) [(libspecr link, size.rs)](https://github.com/minirust/specr/blob/15200eb5e676e2ee91f43bd79e674f8fc32e5348/libspecr/src/size.rs?plain=1#L72-L76)
```coq
Definition tail_offset_of_align (hend: nat) (ea: expr) : expr :=
  (let: "t" := ea in
   BinOp (IntOp IAdd usize) #hend
     (BinOp (IntOp IRem usize)
        (BinOp (IntOp ISub usize) "t" (BinOp (IntOp IRem usize) #hend "t")) "t"))%E.
```

**`field_addr_expr`** — the address of a field of a struct in `drop_boxes`: its static offset, but a tail of a trait-object kind at the tail offset at the metadata of the struct (`tail_offset_of_align`, as `PETail`) *(typing/place_resolve.v:875)*
```coq
Definition field_addr_expr (e em: expr) (Lay: struct_layout) (u: bool) (𝔄l: syn_typel)
    (j: nat) (𝔅: syn_type) (b: bool) : expr :=
  if u && b && bool_decide (syn_kind 𝔅 = MKVtable) then
    (e +ₗ tail_offset_of_align (sl_size (struct_hlay Lay (syn_mty <$> take j 𝔄l)))
      (UnOp (AlignOfOp (lm_strategy (syn_meta 𝔅))) em))%E
  else (e +ₗ #(struct_goffset Lay u 𝔄l PMThin j))%E.
```

**`drop_boxes`** — the program freeing the pointees of the box nodes of a place, at the address computed by `e`, with the metadata computed by `em` (used only at the tails of a trait-object kind) *(typing/place_resolve.v:900)*
```coq
Fixpoint drop_boxes {𝔄} (lt: lty 𝔄) (e em: expr) : expr :=
  match lt with
  | @OwnPtrLty _ _ 𝔄' n lt' =>
      if own_freeb n lt' then
        (drop_boxes lt' (ptr_load_expr 𝔄' e) (meta_expr 𝔄' e);;
         new_delete.delete [size_expr 𝔄' e; align_expr 𝔄' e; ptr_load_expr 𝔄' e])%E
      else (#☠)%E
  | @GStructLty _ _ 𝔄l Lay u lts =>
      (fix go {𝔅l} (j: nat) (lts: hlist lty 𝔅l) {struct lts} : expr :=
        match lts with
        | +[] => (#☠)%E
        | @hcons _ _ 𝔅 _ lt lts' =>
            (drop_boxes lt (field_addr_expr e em Lay u 𝔄l j 𝔅 (hnilb lts')) em;;
             go (S j) lts')%E
        end) _ 0%nat lts
  | @SumLty _ _ 𝔄l EL _ i lt' => drop_boxes lt' (e +ₗ #(enum_offset EL 𝔄l i))%E (#☠)%E
  | @ArrayLty _ _ 𝔅 n lt' =>
      (fix go (j k: nat) {struct k} : expr :=
        match k with
        | O => (#☠)%E
        | S k => (drop_boxes lt' (e +ₗ #(j * syn_bsize 𝔅)%nat) #☠;; go (S j) k)%E
        end) 0%nat n
  | @ConcatLty _ _ 𝔅 lt1 lt2 px =>
      if px_end px then (#☠)%E
      else (drop_boxes lt1 e #☠;; drop_boxes lt2 (e +ₗ px_expr px (syn_bsize 𝔅)) #☠)%E
  | AsSliceLty _ _ lt' => drop_boxes lt' e (#☠)%E
  | _ => (#☠)%E
  end.
```

**`ls_size_align_msize`** — MiniRust's `ComputeSize` of the layout of a type at the metadata of a valid pointee is its size `syn_msize` *(typing/ltype.v:5774)*
```coq
Lemma ls_size_align_msize vtl 𝔄 pm l :
  syn_vsized 𝔄 →
  pm_kind pm = syn_kind 𝔄 →
  syn_kind 𝔄 ≠ MKVtable →
  ptr_valid_range l (syn_msize 𝔄 pm) →
  ls_size_align vtl (lm_strategy (syn_meta 𝔄)) (pm_mval pm) = Some (syn_msize 𝔄 pm, syn_align 𝔄).
```

**`tctx_drop_vplace_shr`** — drop a shared-reference place *(typing/place_pshr.v:2101)*
```coq
Lemma tctx_drop_vplace_shr {𝔄} E L p κ (lt: lty 𝔄) :
  tctx_incl E L
    +[p ◁ₗ ShrLty lt κ]
    +[]
    (λ post _, post -[]).
```

### Forget

**`type_forget_place_instr`** — forget a (compound) place at a movable position: it becomes `Moved (lty_fold lt)` at a new (irrelevant) value; its ghost ownership is leaked, nothing resolved (program `Seq Skip Skip`: the cells of its bytes are dropped); below an unfolded union whose field has the hole in its region, and with a valid sibling, only a place without cells (`PctxMoveOk K`: `PctxMoveNoCell K` or `PctxUExcl K`) *(typing/place_forget.v:72)*
```coq
Lemma type_forget_place_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K}
    `{!PctxMovable K} `{!PctxMoveOk K} (lt: lty 𝔅) :
  lty_forget lt →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (Moved (lty_fold lt))])
    (λ post '-[x], λ mask π, ∀ y, post -[(pctx_set K x.1 y, x.2)] mask π).
```

**`type_forget_oplace_uninit_instr`** — the same on an owned path without sums, into `OfTy (↯{syn_align 𝔅} (syn_bsize 𝔅))` (the context retyped) *(typing/place_forget.v:269)*
```coq
Lemma type_forget_oplace_uninit_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p n (K: pctx 𝔅 𝔄)
    `{!PctxOwnedPath K} (lt: lty 𝔅) :
  pctx_no_sum K →
  lty_forget lt →
  typed_instr E L I
    +[p ◁ₗown{n} pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗown{n} pctx_plug (pctx_retype K (uninitₛ (syn_bsize 𝔅) (syn_align 𝔅)))
        (OfTy (↯{syn_align 𝔅} (syn_bsize 𝔅)))])
    (λ post '-[x], λ mask π, ∀ bs, length bs = syn_bsize 𝔅 →
      post -[(pctx_bset (POwn n (pctx_retype K (uninitₛ (syn_bsize 𝔅) (syn_align 𝔅))))
        (x.1.1, pctx_reset K x.1.2 (() : ~~ (uninitₛ (syn_bsize 𝔅) (syn_align 𝔅)))) 0 (inr <$> bs),
        x.2)] mask π).
```

**`type_forget_oplace_uninit_gen_instr`** — the same for a place of any size whose memory is owned (`lty_mfreeb`; an unsized place as the whole pointee of the root or of a box, `pctx_ltail`), into `OfTy (uninit (syn_ulm 𝔅))` at the metadata of its value (`uninit_of`) *(typing/place_forget_gen.v:333)*
```coq
Lemma type_forget_oplace_uninit_gen_instr {𝔅 𝔄} E L I p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
    (lt: lty 𝔅) :
  pctx_no_sum K →
  lty_mfreeb lt = true →
  syn_sized 𝔅 ∨ pctx_ltail (POwn n K) = true →
  typed_instr E L I
    +[p ◁ₗown{n} pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗown{n} pctx_plug (pctx_retype K (ulmₛ 𝔅)) (OfTy (uninit (syn_ulm 𝔅)))])
    (λ post '-[x], λ mask π, ∀ bs, length bs = syn_vbsize (pctx_get K x.1.2) →
      post -[(pctx_bset (POwn n (pctx_retype K (ulmₛ 𝔅)))
        (x.1.1, pctx_reset K x.1.2 (uninit_of (pctx_get K x.1.2))) 0 (inr <$> bs), x.2)] mask π).
```

**`lty_forget`** — side condition of the forget rules and of the overwrites (`pctx_wty`): the place owns its bytes (no blocked or shared-blocked leaf outside the pointees of its pointers); no slice places *(typing/pctx_acc.v:70)*
```coq
Fixpoint lty_forget {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | OfTy _ | Moved _ | OfRes _ | ShrLty _ _ | UniqLty _ _ | ResUniqLty _ _ | OwnPtrLty _ _
  | MaybeMoved _ _ => True
  | GStructLty _ u lts => u = false ∧
      (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_sized lt' ∧ lty_forget lt' ∧ go lts'
        end) _ lts
  | SumLty _ _ _ lt' => lty_sized lt' ∧ lty_forget lt'
  (* An unfolded union: every valid field. *)
  | UnionLty _ _ lts => foldr and True
      (hcmap (λ _ ol, match ol with Some lt' => lty_sized lt' ∧ lty_forget lt' | None => True end) lts)
  | OpenedLty lt' _ _ _ => lty_forget lt'
  (* An enum at any variant: every component. *)
  | SumAnyLty _ lts => foldr and True (hcmap (λ _ lt', lty_sized lt' ∧ lty_forget lt') lts)
  | _ => False
  end.
```

### Unfold and fold

#### Boxes, references, structs, arrays, enums

**`type_unfold_vplace_struct_instr`** — struct into `StructLty` of its fields *(typing/place_view.v:526)*
```coq
Lemma type_unfold_vplace_struct_instr {𝔅l 𝔄} `{!TCForall Sized 𝔅l} E L I p Lay
    (K: pctx (structₛ Lay 𝔅l) 𝔄)
    `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔅l) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (struct_ty Lay tyl))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))])
    (λ post '-[x], post -[x]).
```

**`type_fold_vplace_struct_instr`** — fields back into the struct *(typing/place_view.v:538)*
```coq
Lemma type_fold_vplace_struct_instr {𝔅l 𝔄} E L I p Lay (K: pctx (structₛ Lay 𝔅l) 𝔄)
    `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔅l) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (struct_ty Lay tyl))])
    (λ post '-[x], post -[x]).
```

**`type_unfold_vplace_uniq_instr`** — nested `&uniq` into `UniqLty` *(typing/place_view.v:550)*
```coq
Lemma type_unfold_vplace_uniq_instr {𝔅 𝔄} E L I p (K: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxNoRes K}
    `{!PctxVRoot K} (ty: type 𝔅) κ' :
  lctx_lft_alive E L (pctx_lft K ⊓ κ') →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (&uniq{κ'} ty))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (UniqLty (OfTy ty) κ')])
    (λ post '-[x], post -[x]).
```

**`type_fold_vplace_uniq_instr`** — … and back *(typing/place_view.v:561)*
```coq
Lemma type_fold_vplace_uniq_instr {𝔅 𝔄} E L I p (K: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxNoRes K}
    `{!PctxVRoot K} (ty: type 𝔅) κ' :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (UniqLty (OfTy ty) κ')]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (&uniq{κ'} ty))])
    (λ post '-[x], λ mask π, ∀ d g idx,
      post -[(pctx_set K x.1 (uniq_bor_set_meta (pctx_get K x.1) d g idx), x.2)]
        mask π).
```

**`type_unfold_vplace_own_any_instr`** — nested box into `OwnPtrLty` (at any hole, also the whole referent of a unique borrow, below nested unique borrows and in the tail of a struct with an unsized tail) *(typing/place_proj_cases.v:2222)*
```coq
Lemma type_unfold_vplace_own_any_instr {𝔅 𝔄} E L I p (K: pctx (boxₛ 𝔅) 𝔄)
    `{!PctxNoRes K} `{!PctxVRoot K} n (ty: type 𝔅) :
  syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (own_ty n ty))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OwnPtrLty n (OfTy ty))])
    (λ post '-[x], post -[x]).
```

**`type_fold_vplace_own_any_instr`** — fold it back: the box value is unchanged (it records the bytes of its pointee) *(typing/place_proj_cases.v:2254)*
```coq
Lemma type_fold_vplace_own_any_instr {𝔅 𝔄} E L I p (K: pctx (boxₛ 𝔅) 𝔄)
    `{!PctxNoRes K} `{!PctxVRoot K} n (ty: type 𝔅) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OwnPtrLty n (OfTy ty))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (own_ty n ty))])
    (λ post '-[x], post -[x]).
```

**`type_unfold_vplace_shr_instr`** — nested `&shr` into `ShrLty` *(typing/place_view.v:574)*
```coq
Lemma type_unfold_vplace_shr_instr {𝔅 𝔄} E L I p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoRes K}
    `{!PctxVRoot K} κ (ty: type 𝔅) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (&shr{κ} ty)%T)]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (ShrLty (OfTy ty) κ)])
    (λ post '-[x], post -[x]).
```

**`type_fold_vplace_shr_instr`** — … and back *(typing/place_view.v:586)*
```coq
Lemma type_fold_vplace_shr_instr {𝔅 𝔄} E L I p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoRes K}
    `{!PctxVRoot K} κ (ty: type 𝔅) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (ShrLty (OfTy ty) κ)]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (&shr{κ} ty)%T)])
    (λ post '-[x], post -[x]).
```

**`type_unfold_vplace_array_instr`** — array into its elements *(typing/array.v:47)*
```coq
Lemma type_unfold_vplace_array_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅)
    `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (array_ty n ty))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (ArrayFieldsLty n 𝔄 (hmap (λ _ ty, OfTy ty) (hreplicate n ty)))])
    (λ post '-[x], post -[x]).
```

**`type_fold_vplace_array_instr`** — … and back *(typing/array.v:55)*
```coq
Lemma type_fold_vplace_array_instr {𝔄 𝔅} E L I p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
    `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (ArrayFieldsLty n 𝔄 (hmap (λ _ ty, OfTy ty) (hreplicate n ty)))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (array_ty n ty))])
    (λ post '-[x], post -[x]).
```

**`type_fold_vplace_sum_deep_instr`** — fold a `SumLty` (variant known) back into the enum type *(typing/place_view.v:622)*
```coq
Lemma type_fold_vplace_sum_deep_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoRes K}
    `{!PctxVRoot K}
    (tyl: typel 𝔄l) i :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SumLty EL tyl i (OfTy (tyl +!! i)))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (enum_ty EL tyl))])
    (λ post '-[x], post -[x]).
```

#### Under a place shared as a whole

In `Owned` mode below no unique borrow (`pctx_uend K = None`: the body of a unique borrow is pinned to the place type below it), the contents of `ShrBlocked lt α` whose leaves are unblocked `OfTy` leaves fold into the shared-blocked leaf `ShrBlocked (OfTy (lty_fold lt)) α`, and back (`typing/place_shrblk_conv.v`; an instruction `Seq Skip Skip` each): the shared view does not change, the contents are converted under the inheritance.

**`type_shrblk_fold_struct_instr`** — a shared-blocked struct of its fields into the shared-blocked leaf of the struct *(typing/place_shrblk_conv.v:267)*
```coq
Lemma type_shrblk_fold_struct_instr {𝔄l 𝔄} E L I p Lay (K: pctx (structₛ Lay 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) α :
  pctx_uend K = None →
  lctx_lft_alive E L (pctx_lft K) →
  typed_ctx_instr E L I
    +[p ◁ₗ pctx_plug K (ShrBlocked (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) α)]
    (Seq Skip Skip)
    L
    I
    (const +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy (struct_ty Lay tyl)) α)])
    (λ post '-[x], post -[x]).
```

**`type_shrblk_unfold_struct_instr`** — and back (sized fields, `forallb syn_sized`) *(typing/place_shrblk_conv.v:233)*
```coq
Lemma type_shrblk_unfold_struct_instr {𝔄l 𝔄} E L I p Lay (K: pctx (structₛ Lay 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) α :
  pctx_uend K = None →
  forallb syn_sized 𝔄l →
  lctx_lft_alive E L (pctx_lft K) →
  typed_ctx_instr E L I
    +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy (struct_ty Lay tyl)) α)]
    (Seq Skip Skip)
    L
    I
    (const +[p ◁ₗ pctx_plug K (ShrBlocked (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) α)])
    (λ post '-[x], post -[x]).
```

**`type_shrblk_fold_array_instr`** — the shared-blocked slice place of the elements of an array into the shared-blocked leaf of the array *(typing/place_shrblk_conv.v:326)*
```coq
Lemma type_shrblk_fold_array_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) α :
  pctx_uend K = None →
  lctx_lft_alive E L (pctx_lft K) →
  typed_ctx_instr E L I
    +[p ◁ₗ pctx_plug K (ShrBlocked (AsSliceLty n ty (SliceLty (OfTy ty))) α)]
    (Seq Skip Skip)
    L
    I
    (const +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy (array_ty n ty)) α)])
    (λ post '-[x], post -[x]).
```

**`type_shrblk_unfold_array_instr`** — and back *(typing/place_shrblk_conv.v:298)*
```coq
Lemma type_shrblk_unfold_array_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔄) α :
  pctx_uend K = None →
  lctx_lft_alive E L (pctx_lft K) →
  typed_ctx_instr E L I
    +[p ◁ₗ pctx_plug K (ShrBlocked (OfTy (array_ty n ty)) α)]
    (Seq Skip Skip)
    L
    I
    (const +[p ◁ₗ pctx_plug K (ShrBlocked (AsSliceLty n ty (SliceLty (OfTy ty))) α)])
    (λ post '-[x], post -[x]).
```

#### Unique borrows of slices

**`type_uniq_slice_to_vplace_instr`** — a unique borrow of a slice as the place of its referent, the slice place of its elements (`p ◁ₗ{κ} SliceLty ty`, rooted at the fat pointer) *(typing/slice_uniq_place.v:113)*
```coq
Lemma type_uniq_slice_to_vplace_instr {𝔄} `{!Sized 𝔄} E L I p κ (ty: type 𝔄) :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ᵥ &uniq{κ} (slice_ty ty)]
    Skip
    (λ _, +[p ◁ₗ{κ} SliceLty (OfTy ty)])
    (λ post '-[m], post -[(m, [])]).
```

**`type_vplace_slice_to_uniq_instr`** — and back (the slice node folded into the root bytes, at the fixed length of the borrow) *(typing/slice_uniq_place.v:152)*
```coq
Lemma type_vplace_slice_to_uniq_instr {𝔄} `{!Sized 𝔄} E L I p κ (ty: type 𝔄) :
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ₗ{κ} SliceLty (OfTy ty)]
    Skip
    (λ _, +[p ◁ᵥ &uniq{κ} (slice_ty ty)])
    (λ post '-[x], λ mask π, ∀ (d g: nat) (idx: Idx),
      post -[uniq_bor_set_meta (𝔄:=sliceₛ 𝔄) x.1 d g idx] mask π).
```

**`type_vplace_ofty_to_slice_instr`** — the slice leaf at a whole unsized hole (`pctx_fhole K`: the whole referent of the innermost unique borrow, a hole on a tail path of the pointee of a nested box, or a hole of a view) as the slice place of its elements *(typing/place_fat.v:2871)*
```coq
Lemma type_vplace_ofty_to_slice_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p (K: pctx (sliceₛ 𝔄) 𝔅)
    `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
  pctx_fhole K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (slice_ty ty))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty (OfTy ty))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_slice_to_ofty_instr`** — and back, at a hole of `pctx_fwhole K` (below no shared reference, only the whole pointee of a nested box: the alignment of the slice) *(typing/place_fat.v:2893)*
```coq
Lemma type_vplace_slice_to_ofty_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p (K: pctx (sliceₛ 𝔄) 𝔅)
    `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
  pctx_fwhole K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (OfTy ty))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (slice_ty ty))])
    (λ post '-[x], post -[x]).
```

**`pctx_fhole`** — the hole is a whole place of its own metadata: below no shared reference, the whole referent of the innermost unique borrow or a hole on a tail path of the pointee of a box that is not the root (`pctx_nbfat false`); or a hole of a view not below a resolved unique borrow *(typing/place_view.v:375)*
```coq
Definition pctx_fhole {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  if pctx_no_shr K then (if pctx_uend K is Some _ then true else false) || pctx_nbfat false K
  else negb (wp_res (pctx_pos K)).
```

**`pctx_fwhole`** — the same, with only the whole pointee of a box that is not the root (`pctx_nbfat true`) below no shared reference *(typing/place_view.v:381)*
```coq
Definition pctx_fwhole {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  if pctx_no_shr K then (if pctx_uend K is Some _ then true else false) || pctx_nbfat true K
  else negb (wp_res (pctx_pos K)).
```

**`pctx_nbfat`** — the hole is on a tail path of the pointee of a box that is not the root of the place (`w`: the whole pointee) *(typing/place_view.v:368)*
```coq
Definition pctx_nbfat {𝔅 𝔄} (w: bool) (K: pctx 𝔅 𝔄) : bool :=
  match K with GPOwn _ _ K | PUniq _ K => pctx_nbin w K | _ => false end.
```

**`pctx_nbin`** — the hole is on a tail path of the pointee of a box of the context: `K = pctx_app K0 (POwn n K2)` with `pctx_btail w K2` *(typing/place_view.v:357)*
```coq
Fixpoint pctx_nbin {𝔅 𝔄} (w: bool) (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole | PShr _ _ | PResUniq _ _ => false
  | GPOwn b _ K => (negb b && pctx_btail w K) || pctx_nbin w K
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PUniq _ K
  | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_nbin w K
  end.
```

**`pctx_btail`** — the context is a tail path whose head fields block no lifetime (`w`: the empty context only) *(typing/place_view.v:346)*
```coq
Fixpoint pctx_btail {𝔅 𝔄} (w: bool) (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | GPField _ u lb K la => negb w && u && hnilb la &&
      (if pat_blk_lfts (PatStruct (hcmap (λ _ lt, lty_pat lt) lb)) is [] then true else false) &&
      pctx_btail w K
  | _ => false
  end.
```

#### Boxes and fat positions in owned places

**`tctx_own_to_oplace_gen`** — a box of any pointee that is sized or has a length (e.g. a slice) as an owned place whose leaf at the root is the whole pointee *(typing/place_own.v:341)*
```coq
Lemma tctx_own_to_oplace_gen {𝔄} E L p n (ty: type 𝔄) :
  syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin →
  tctx_incl E L
    +[p ◁ᵥ own_ty n ty]
    +[p ◁ₗown{n} OfTy ty]
    (λ post '-[a], post -[(a, [])]).
```

**`tctx_unfold_oplace_own`** — a box inside an owned place (below one owned pointer) unfolded into its node; its pointee sized or with a length *(typing/place_own.v:708)*
```coq
Lemma tctx_unfold_oplace_own {𝔅 𝔄} E L p n' (K: pctx (boxₛ 𝔅) 𝔄) `{!PctxOwnedPath K} n (ty: type 𝔅)
    :
  syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin →
  pctx_mode K 1 = 1%nat →
  tctx_incl E L
    +[p ◁ₗown{n'} pctx_plug K (OfTy (own_ty n ty))]
    +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (OfTy ty))]
    (λ post '-[x], post -[x]).
```

**`tctx_own_slice_to_oplace`** — a box of a slice as the place of its pointee, the slice place of its elements (`p ◁ₗown{n} SliceLty ty`, rooted at the fat pointer) *(typing/slice_own_place.v:330)*
```coq
Lemma tctx_own_slice_to_oplace {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ᵥ own_ty n (slice_ty ty)]
    +[p ◁ₗown{n} SliceLty (OfTy ty)]
    (λ post '-[a], post -[(a, [])]).
```

**`tctx_oplace_slice_to_own`** — and back *(typing/slice_own_place.v:360)*
```coq
Lemma tctx_oplace_slice_to_own {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗown{n} SliceLty (OfTy ty)]
    +[p ◁ᵥ own_ty n (slice_ty ty)]
    (λ post '-[x], post -[x.1]).
```

**`tctx_oplace_own_slice_unfold`** — a box of a slice inside an owned place (a field, an element, at any depth) as the slice place of its elements *(typing/slice_own_place.v:476)*
```coq
Lemma tctx_oplace_own_slice_unfold {𝔄 ℭ} `{!Sized 𝔄} E L p n' (K: pctx (boxₛ (sliceₛ 𝔄)) ℭ)
    `{!PctxOwnedPath K} n (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (OfTy (slice_ty ty)))]
    +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (SliceLty (OfTy ty)))]
    (λ post '-[x], post -[x]).
```

**`tctx_oplace_own_slice_fold`** — and back *(typing/slice_own_place.v:486)*
```coq
Lemma tctx_oplace_own_slice_fold {𝔄 ℭ} `{!Sized 𝔄} E L p n' (K: pctx (boxₛ (sliceₛ 𝔄)) ℭ)
    `{!PctxOwnedPath K} n (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (SliceLty (OfTy ty)))]
    +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (OfTy (slice_ty ty)))]
    (λ post '-[x], post -[x]).
```

**`tctx_oplace_ofty_to_slice`** — the whole slice at the root of a box as the slice place of its elements *(typing/place_root.v:35)*
```coq
Lemma tctx_oplace_ofty_to_slice {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗown{n} OfTy (slice_ty ty)]
    +[p ◁ₗown{n} SliceLty (OfTy ty)]
    (λ post '-[x], post -[(x.1, [])]).
```

**`tctx_oplace_slice_to_ofty`** — and back *(typing/place_root.v:44)*
```coq
Lemma tctx_oplace_slice_to_ofty {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗown{n} SliceLty (OfTy ty)]
    +[p ◁ₗown{n} OfTy (slice_ty ty)]
    (λ post '-[x], post -[(x.1, [])]).
```

#### Structs with an unsized tail

**`type_unfold_vplace_tstruct_instr`** — the leaf `OfTy S` of a struct with a slice tail at a whole unsized hole (`pctx_fhole K`: the whole referent of a unique borrow, a hole on a tail path of the pointee of a nested box, or a hole of a view) unfolded into the place of its head fields and of its tail as a leaf at a fat position (`tstruct_fplace`, stepwise) *(typing/place_fat.v:2770)*
```coq
Lemma type_unfold_vplace_tstruct_instr {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L I p H
    (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
    (tyl: typel 𝔄l) (ty: type 𝔅) :
  pctx_fhole K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (tstruct_fplace H tyl ty)])
    (λ post '-[x], post -[x]).
```

**`type_fold_vplace_tstruct_instr`** — and back *(typing/place_fat.v:2795)*
```coq
Lemma type_fold_vplace_tstruct_instr {𝔄l 𝔅 𝔄} `{!Sized 𝔅} E L I p H
    (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
    (tyl: typel 𝔄l) (ty: type 𝔅) :
  pctx_fhole K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (tstruct_fplace H tyl ty)]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))])
    (λ post '-[x], post -[x]).
```

**`tctx_unfold_oplace_tstruct`** — the leaf `OfTy S` of a struct with a slice tail at a fat position of an owned place unfolded into its head fields and its tail as a leaf (`tstruct_fplace`; a box of `S` with `tctx_own_to_oplace_gen`) *(typing/place_fat.v:2152)*
```coq
Lemma tctx_unfold_oplace_tstruct {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L p n H
    (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) (ty: type 𝔅) :
  pctx_hfat K true = true →
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))]
    +[p ◁ₗown{n} pctx_plug K (tstruct_fplace H tyl ty)]
    (λ post '-[x], post -[x]).
```

**`tctx_unfold_oplace_tstruct_vtable`** — the leaf `OfTy S` of a struct with an unsized tail (e.g. a trait-object tail, `S<dyn Tr>`) at a fat position of an owned place unfolded into its fields as leaves (`tstruct_lplace`; the tail at the offset of its value-dependent alignment) *(typing/place_fat.v:3004)*
```coq
Lemma tctx_unfold_oplace_tstruct_vtable {𝔄l 𝔗 𝔄} `{!TCForall Sized 𝔄l} E L p n H
    (K: pctx (tstructₛ H (𝔄l ++ [𝔗])) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) (ty: type 𝔗) :
  pctx_hfat K true = true →
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[ty])))]
    +[p ◁ₗown{n} pctx_plug K (tstruct_lplace H tyl ty)]
    (λ post '-[x], post -[x]).
```

**`tctx_fold_oplace_tstruct`** — and back *(typing/place_fat.v:2180)*
```coq
Lemma tctx_fold_oplace_tstruct {𝔄l 𝔅 𝔄} `{!Sized 𝔅} E L p n H
    (K: pctx (tstructₛ H (𝔄l ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) (ty: type 𝔅) :
  pctx_hfat K true = true →
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (tstruct_fplace H tyl ty)]
    +[p ◁ₗown{n} pctx_plug K (OfTy (tstruct_ty H (tyl h++ +[slice_ty ty])))]
    (λ post '-[x], post -[x]).
```

**`tctx_oplace_tstruct_tail_to_slice`** — in place at a fat position of an owned place, the tail leaf `OfTy (slice_ty ty)` of a struct as the slice place of its elements (any, also blocked, head fields; the alignment from the struct's padding) *(typing/place_fat.v:2395)*
```coq
Lemma tctx_oplace_tstruct_tail_to_slice {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L p n H
    (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (lb: hlist lty 𝔄lb)
    (ty: type 𝔅) :
  pctx_hfat K true = true →
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))]
    +[p ◁ₗown{n} pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))]
    (λ post '-[x], post -[x]).
```

**`tctx_oplace_tstruct_slice_to_tail`** — and back *(typing/place_fat.v:2423)*
```coq
Lemma tctx_oplace_tstruct_slice_to_tail {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L p n H
    (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxOwnedPath K} (lb: hlist lty 𝔄lb)
    (ty: type 𝔅) :
  pctx_hfat K true = true →
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))]
    +[p ◁ₗown{n} pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))]
    (λ post '-[x], post -[x]).
```

**`type_tstruct_tail_to_slice_instr`** — the same at a whole unsized hole (`pctx_fhole K`; simple, unblocked head fields) *(typing/place_fat.v:2815)*
```coq
Lemma type_tstruct_tail_to_slice_instr {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L I p H
    (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
    (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
  pctx_fhole K →
  pat_blk_lfts (lty_pat (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))) = [] →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))])
    (λ post '-[x], post -[x]).
```

**`type_tstruct_slice_to_tail_instr`** — and back *(typing/place_fat.v:2843)*
```coq
Lemma type_tstruct_slice_to_tail_instr {𝔄lb 𝔅 𝔄} `{!Sized 𝔅} E L I p H
    (K: pctx (tstructₛ H (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
    (lb: hlist lty 𝔄lb) (ty: type 𝔅) :
  pctx_fhole K →
  pat_blk_lfts (lty_pat (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))) = [] →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (GStructLty H true (lb h++ +[SliceLty (OfTy ty)]))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (GStructLty H true (lb h++ +[OfTy (slice_ty ty)]))])
    (λ post '-[x], post -[x]).
```

#### Unions

An unfolded union is `UnionLty UL tyl lts`, with one optional child per field (`None`: an invalid field). The field `i` is reached by the context step `PUnionF UL tyl os i w K`, whose other fields `os` are the places of the siblings (`None`: an invalid field). The bytes of the union are in a counting storage whose tokens its valid fields hold, so the valid fields (any places, e.g. with shared-blocked or borrowed parts) are used independently; a union whose children are leaves is the leaf of its folded type.

**`union_merge`** — the chunks `rc` of a union with field `i` at the bytes `fb` *(typing/bytes_layout.v:1454)*
```coq
Definition union_merge (UL: union_layout) (𝔄l: syn_typel) (rc: list (list fbyte))
    (i: fin (length 𝔄l)) (fb: list fbyte) : list (list fbyte) :=
  union_merge_at (union_chs UL 𝔄l) rc (union_offset UL 𝔄l i) fb.
```

**`syn_fbytes_ok`** — some fancy bytes of a value (at some well-formed registry) *(typing/bytes_layout.v:1483)*
```coq
Definition syn_fbytes_ok {𝔄} (x: ~~𝔄) (fbs: list fbyte) : Prop :=
  ∃ R, reg_wf R ∧ syn_fbytes R x fbs.
```

**`union_get`** — the value of field `i` (a default if the entry is `None`) *(typing/union.v:279)*
```coq
Definition union_get {UL 𝔄l} (i: fin (length 𝔄l)) (x: ~~(unionₛ UL 𝔄l)) (w: ~~(𝔄l !!ₗ i))
    : ~~(𝔄l !!ₗ i) :=
  default w (x.2 -!! i).
```

**`union_put`** — set entry `i` (the other entries are kept) *(typing/union.v:282)*
```coq
Definition union_put {UL 𝔄l} (i: fin (length 𝔄l)) (x: ~~(unionₛ UL 𝔄l)) (y: ~~(𝔄l !!ₗ i))
    : ~~(unionₛ UL 𝔄l) :=
  (x.1, pset x.2 i (Some y)).
```

Rules (`typing/place_union.v`): the unfold (U) and the fold (F) between the leaf of a union and the unfolded union of the leaves of its valid fields keep the value, in any mode of the hole (also below `&uniq`); the unfolded union owns its bytes in a counting storage whose tokens its fields hold, so the valid fields that may embed cells must be apart from the other valid fields (`uapart`). A cell-free valid field is invalidated (I), (IL) (its entry becomes `None`, the bytes stay). A field is written at the leaf (`type_write_union_field_instr`, below no union field with valid siblings); a valid field is read through `&U` by unfolding the shared view.

**`uleaves`** — the children of an unfolded union whose fields valid in `vm` are the leaves of their types *(typing/place_union_node.v:178)*
```coq
Definition uleaves {𝔄l} (tyl: typel 𝔄l) (vm: list bool) : hlist (λ 𝔄, option (lty 𝔄)) 𝔄l :=
  uofty (usel tyl vm).
```

**`uapart`** — the valid fields of `vm` that may embed cells are apart (field ranges) from the other valid fields of `vm` *(typing/ltype.v:2640)*
```coq
Definition uapart (UL: union_layout) (𝔅l: syn_typel) (vm: list bool) : Prop :=
  ∀ i j: fin (length 𝔅l), i ≠ j → vm !! fin_to_nat i = Some true →
    vm !! fin_to_nat j = Some true → ¬ syn_nocell (𝔅l !!ₗ i) →
    (union_offset UL 𝔅l i + syn_bsize (𝔅l !!ₗ i) ≤ union_offset UL 𝔅l j ∨
     union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j) ≤ union_offset UL 𝔅l i)%nat.
```

**`type_unfold_vplace_union_instr`** — (U) unfold a union into the leaves of its fields valid in `vm` (at any hole; below a shared reference a change of the view), if the valid entries of the value are those of `vm`; the fields of `vm` that may embed cells are apart from the others (`uapart`; value unchanged) *(typing/place_union.v:903)*
```coq
Lemma type_unfold_vplace_union_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p
    (K: pctx (unionₛ UL 𝔄l) 𝔄)
    `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) (vm: list bool) :
  uapart UL 𝔄l vm →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl vm))])
    (λ post '-[x], λ mask π, upat_p (pctx_get K x.1).2 = vm ∧ post -[x] mask π).
```

**`type_fold_vplace_union_instr`** — (F) fold a union whose valid fields are leaves `OfTy u_j` into the leaf of `union_ty UL (uftys tyl os)` (value unchanged) *(typing/place_union.v:955)*
```coq
Lemma type_fold_vplace_union_instr {UL 𝔄l 𝔄} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
    `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uofty os))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (union_ty UL (uftys tyl os)))])
    (λ post '-[x], post -[x]).
```

**`type_union_invalidate_vplace_instr`** — (I) invalidate the cell-free valid field `j` of a union of leaves: its entry becomes `None` (the bytes stay, the ghost ownership of the field is leaked), in any mode of the hole *(typing/place_union.v:1057)*
```coq
Lemma type_union_invalidate_vplace_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p
    (K: pctx (unionₛ UL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (vm: list bool) (j: fin (length 𝔄l)) :
  NoCell (𝔄l !!ₗ j) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl vm))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl (<[fin_to_nat j:=false]> vm)))])
    (λ post '-[x], post
      -[(pctx_set K x.1 ((pctx_get K x.1).1, pset (pctx_get K x.1).2 j None), x.2)]).
```

**`type_union_invalidate_leaf_vplace_instr`** — (IL) the same on the union leaf `OfTy (union_ty UL tyl)` *(typing/place_union.v:1134)*
```coq
Lemma type_union_invalidate_leaf_vplace_instr {UL 𝔄l 𝔄} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (j: fin (length 𝔄l)) :
  NoCell (𝔄l !!ₗ j) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))])
    (λ post '-[x], post
      -[(pctx_set K x.1 ((pctx_get K x.1).1, pset (pctx_get K x.1).2 j None), x.2)]).
```

**`type_union_validate_leaf_vplace_instr`** — (V) validate the cell-free field `j` of a union leaf at the bytes of its chunks (a transmute, for a field type without ghost ownership): entry `j` becomes a value valid at the chunks (`uvalid_at`; one exists: a spec precondition), the bytes stay; a field other than the one written is then read by (U) and the generic read *(typing/place_union.v:1348)*
```coq
Lemma type_union_validate_leaf_vplace_instr {UL 𝔄l 𝔄} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (j: fin (length 𝔄l)) :
  NoCell (𝔄l !!ₗ j) →
  GhostTrivial (tyl +!! j) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))])
    (λ post '-[x], λ mask π, (∃ z, uvalid_at (pctx_get K x.1) j z) ∧
      ∀ z, uvalid_at (pctx_get K x.1) j z →
        post -[(pctx_set K x.1 ((pctx_get K x.1).1, pset (pctx_get K x.1).2 j (Some z)), x.2)] mask
          π).
```

**`uvalid_at`** — a value of field `j` valid at the chunks of a union: the union value with entry `j` at it is valid (its bytes decode to it) *(typing/place_union.v:1234)*
```coq
Definition uvalid_at {UL 𝔄l} (y: ~~(unionₛ UL 𝔄l)) (j: fin (length 𝔄l)) (z: ~~(𝔄l !!ₗ j)) : Prop :=
  is_Some (syn_fval (𝔄:=unionₛ UL 𝔄l) (y.1, pset y.2 j (Some z))).
```

**`type_union_invalidate_node_vplace_instr`** — (I) at a node: invalidate the valid field `j` of any unfolded union whose child `j` is the cell-free leaf `OfTy (tyl +!! j)` (the other children are any places, e.g. with shared-blocked parts), outside the whole referent of a unique borrow (`pctx_uend K = None`) *(typing/place_union.v:1751)*
```coq
Lemma type_union_invalidate_node_vplace_instr {UL 𝔄l 𝔄} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)
    (j: fin (length 𝔄l)) :
  pctx_uend K = None →
  lts +!! j = Some (OfTy (tyl +!! j)) →
  NoCell (𝔄l !!ₗ j) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (UnionLty UL tyl lts)]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (UnionLty UL tyl (hlist_set lts j None))])
    (λ post '-[x], post
      -[(pctx_set K x.1 ((pctx_get K x.1).1, pset (pctx_get K x.1).2 j None), x.2)]).
```

**`type_union_invalidate_cell_vplace_instr`** — (I-c) invalidate the valid field `j` of a union of leaves, whose type may have cells, below no union field with valid siblings (`PctxUExcl K`; also below `&uniq`): the cells of the field are moved out and leaked, its bytes become `fb` (`ufield_forget`), recorded above the union (`pctx_bset`), and its entry becomes `None` *(typing/place_union.v:2138)*
```coq
Lemma type_union_invalidate_cell_vplace_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p
    (K: pctx (unionₛ UL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K} (tyl: typel 𝔄l) (vm: list bool)
    (j: fin (length 𝔄l)) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl vm))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl (<[fin_to_nat j:=false]> vm)))])
    (λ post '-[x], λ mask π, ∀ fb, ufield_forget j (pctx_get K x.1) fb →
      post -[(pctx_bset K (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 j fb,
        pset (pctx_get K x.1).2 j None)) (union_offset UL 𝔄l j) fb, x.2)] mask π).
```

**`type_union_invalidate_leaf_cell_vplace_instr`** — (IL-c) the same on the union leaf `OfTy (union_ty UL tyl)` *(typing/place_union.v:1165)*
```coq
Lemma type_union_invalidate_leaf_cell_vplace_instr {UL 𝔄l 𝔄} E L I p
    (K: pctx (unionₛ UL 𝔄l) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K} (tyl: typel 𝔄l)
    (j: fin (length 𝔄l)) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))])
    (λ post '-[x], λ mask π, ∀ fb, ufield_forget j (pctx_get K x.1) fb →
      post -[(pctx_bset K (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 j fb,
        pset (pctx_get K x.1).2 j None)) (union_offset UL 𝔄l j) fb, x.2)] mask π).
```

**`ufield_forget`** — the bytes of field `j` after its cells are forgotten: plain bytes of its size that keep the plain bytes of the chunks if entry `j` is valid, bytes that leave the chunks unchanged otherwise *(typing/place_union.v:503)*
```coq
Definition ufield_forget {UL 𝔄l} (j: fin (length 𝔄l)) (y: ~~(unionₛ UL 𝔄l)) (fb: list fbyte)
    : Prop :=
  length fb = syn_bsize (𝔄l !!ₗ j) ∧
  match y.2 -!! j with
  | Some _ => (∃ bs, fb = inr <$> bs) ∧ ∀ k p b, y.1 !! k ≫= (.!! p) = Some (inr b) →
      union_merge UL 𝔄l y.1 j fb !! k ≫= (.!! p) = Some (inr b)
  | None => union_merge UL 𝔄l y.1 j fb = y.1
  end.
```

**`type_write_union_field_instr`** — write field `i` (its type may have cells; the other valid entries must be cell-free) of a union leaf at any hole below no union field with valid siblings (`PctxUExcl K`), also below `&uniq` *(typing/place_union.v:1804)*
```coq
Lemma type_write_union_field_instr {UL 𝔄l 𝔄} E L I p pb (K: pctx (unionₛ UL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K} (tyl: typel 𝔄l) i :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl)); pb ◁ᵥ (tyl +!! i)]
    ((pctx_vexpr K p +ₗ #(union_offset UL 𝔄l i))%E <-{(ty_mty (tyl +!! i))} pb)
    (λ _, +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))])
    (λ post '-[x; b], λ mask π, uothers_nocell (UL:=UL) i (pctx_get K x.1) ∧ ∀ fb,
      syn_fbytes_ok b fb →
      (syn_nocell (𝔄l !!ₗ i) →
        is_Some
          (syn_val
          ((union_merge UL 𝔄l (pctx_get K x.1).1 i fb, ponly i (Some b)) : ~~(unionₛ UL 𝔄l)))) →
      post
        -[(pctx_bset K
        (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 i fb, ponly i (Some b)))
        (union_offset UL 𝔄l i) fb, x.2)] mask π).
```

**`type_write_union_empty_instr`** — (W0) write field `i` of an unfolded union of leaves (e.g. with no valid field), as `type_write_union_field_instr`; the union becomes the leaf of field `i` only *(typing/place_union.v:2001)*
```coq
Lemma type_write_union_empty_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p pb
    (K: pctx (unionₛ UL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K} (tyl: typel 𝔄l) vm i :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl vm)); pb ◁ᵥ (tyl +!! i)]
    ((pctx_vexpr K p +ₗ #(union_offset UL 𝔄l i))%E <-{(ty_mty (tyl +!! i))} pb)
    (λ _, +[p ◁ₗ pctx_plug K (UnionLty UL tyl
      (uleaves tyl (<[fin_to_nat i:=true]> (replicate (length 𝔄l) false))))])
    (λ post '-[x; b], λ mask π, uothers_nocell (UL:=UL) i (pctx_get K x.1) ∧ ∀ fb,
      syn_fbytes_ok b fb →
      (syn_nocell (𝔄l !!ₗ i) →
        is_Some
          (syn_val
          ((union_merge UL 𝔄l (pctx_get K x.1).1 i fb, ponly i (Some b)) : ~~(unionₛ UL 𝔄l)))) →
      post
        -[(pctx_bset K
        (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 i fb, ponly i (Some b)))
        (union_offset UL 𝔄l i) fb, x.2)] mask π).
```

**`tctx_unfold_vplace_shr_union`** — unfold the shared view of a union at some of its valid fields (the others may be valid or not; root form) *(typing/place_union.v:2251)*
```coq
Lemma tctx_unfold_vplace_shr_union {UL 𝔄l 𝔅} `{!TCForall Sized 𝔄l} E L p κ
    (K: pctx (unionₛ UL 𝔄l) 𝔅)
    (tyl: typel 𝔄l) (vm: list bool) :
  tctx_incl E L
    +[p ◁ₗ ShrLty (pctx_plug K (OfTy (union_ty UL tyl))) κ]
    +[p ◁ₗ ShrLty (pctx_plug K (UnionLty UL tyl (uleaves tyl vm))) κ]
    (λ post '-[x], λ mask π, (∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true →
      is_Some ((pctx_get K x.1.2).2 -!! j)) ∧ post -[x] mask π).
```

**`type_unfold_vplace_shr_union_instr`** — the same below a root pointer *(typing/place_union.v:2272)*
```coq
Lemma type_unfold_vplace_shr_union_instr {UL 𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} E L I p
    (K: pctx (at_thin_ptrₛ 𝔅) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} κ (K2: pctx (unionₛ UL 𝔄l) 𝔅) (tyl: typel 𝔄l) (vm: list bool) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 (OfTy (union_ty UL tyl))) κ)]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 (UnionLty UL tyl (uleaves tyl vm))) κ)])
    (λ post '-[x], λ mask π, (∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true →
      is_Some ((pctx_get K2 (pctx_get K x.1).2).2 -!! j)) ∧ post -[x] mask π).
```

**`tctx_fold_vplace_shr_union`** — fold the shared view of a union of leaves (root form) *(typing/place_union.v:2288)*
```coq
Lemma tctx_fold_vplace_shr_union {UL 𝔄l 𝔅} E L p κ (K: pctx (unionₛ UL 𝔄l) 𝔅)
    (tyl: typel 𝔄l) (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
  tctx_incl E L
    +[p ◁ₗ ShrLty (pctx_plug K (UnionLty UL tyl (uofty os))) κ]
    +[p ◁ₗ ShrLty (pctx_plug K (OfTy (union_ty UL (uftys tyl os)))) κ]
    (λ post '-[x], post -[x]).
```

Enums at any variant (`typing/place_sum_any.v`): the join of paths that opened different variants of an owned enum (below unique borrows: `typing/place_sum_any_deep.v`, below). A component is accessed after a case (`type_case_vplace_sumany_deep`) or at the variant known to the specification; the whole node is joined, eliminated, resolved (`lty_resolve_sumany`), forgotten (`lty_forget`) or dropped (`edt_ok_enum_any`). A join by a continuation with a signature per variant (`type_cont_norec_multi`) needs no enum at any variant: the code after it sees a sum place at a known variant, whose discriminant is read by `type_case_vplace_sum_deep` and which is dropped by `edt_ok_enum_known`.

**`tctx_oplace_sum_sumany`** — (join) a sum place at variant `i` as an enum at any variant whose component `i` is its payload; the other components are any places of the folded types of the variants (the payloads of the other paths), with no more receipts *(typing/place_sum_any.v:306)*
```coq
Lemma tctx_oplace_sum_sumany {EL 𝔄l 𝔄} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
    (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) :
  sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
  lty_wf_to (pctx_pos (POwn n K)) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
  (∀ j e mm, lty_num_receipts (lts +!! j) e mm ≤ lty_num_receipts (lts +!! i) e mm) →
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (lts +!! i))]
    +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)]
    (λ post '-[x], post -[x]).
```

**`type_sum_sumany_oplace_instr`** — (join) the same as an instruction of `k` steps that pay up to `k` more receipts of the enum at any variant (`lty_num_receipts` at the place), e.g. a path that did not borrow joined with one that did *(typing/place_sum_any.v:325)*
```coq
Lemma type_sum_sumany_oplace_instr {EL 𝔄l 𝔄} E L I p n (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxOwnedPath K} (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) k :
  sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
  lty_wf_to (pctx_pos (POwn n K)) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
  lty_num_receipts (pctx_plug K (SumAnyLty EL lts)) 0 0 ≤
    lty_num_receipts (pctx_plug K (SumLty EL tyl i (lts +!! i))) 0 0 + k →
  typed_instr E L I
    +[p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (lts +!! i))]
    (skips k Skip)
    (const +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)])
    (λ post '-[x], post -[x]).
```

**`tctx_oplace_ofty_sumany`** — a leaf of an enum as an enum at any variant of leaves *(typing/place_sum_any.v:363)*
```coq
Lemma tctx_oplace_ofty_sumany {EL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxOwnedPath K} (tyl: typel 𝔄l) :
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (OfTy (enum_ty EL tyl))]
    +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))]
    (λ post '-[x], post -[x]).
```

**`tctx_incl_oplace_sumany_elim`** — a conversion from the sum place at every variant to the same target holds from the enum at any variant (the transformer is a case on the variant) *(typing/place_sum_any.v:407)*
```coq
Lemma tctx_incl_oplace_sumany_elim {EL 𝔄l 𝔄 𝔅l ℭl} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxOwnedPath K} (lts: hlist lty 𝔄l)
    (T: tctx 𝔅l) (T': tctx ℭl) trs :
  (∀ j, tctx_incl E L (p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j)) +:: T) T'
    (trs j)) →
  tctx_incl E L
    (p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts) +:: T)
    T'
    (λ post '(x -:: xl), let 'xinj j _ := to_xsum (pctx_get K x.1.2) in trs j post (x -:: xl)).
```

**`tctx_fold_oplace_sumany`** — fold an enum at any variant of leaves into the leaf *(typing/place_sum_any.v:430)*
```coq
Lemma tctx_fold_oplace_sumany {EL 𝔄l 𝔄} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
    (tyl: typel 𝔄l) :
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))]
    +[p ◁ₗown{n} pctx_plug K (OfTy (enum_ty EL tyl))]
    (λ post '-[x], post -[x]).
```

**`tctx_oplace_sumany_map`** — convert the components in place, at every variant *(typing/place_sum_any.v:445)*
```coq
Lemma tctx_oplace_sumany_map {EL 𝔄l 𝔄} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
    (lts lts': hlist lty 𝔄l) trs :
  sumany_tyl lts' = sumany_tyl lts →
  lty_wf_to (pctx_pos (POwn n K)) (SumAnyLty EL lts) (SumAnyLty EL lts') →
  (∀ j e mm, lty_num_receipts (SumAnyLty EL lts') e mm ≤ lty_num_receipts (lts' +!! j) e mm) →
  (∀ j, tctx_incl E L +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))]
    +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) j (lts' +!! j))] (trs j)) →
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)]
    +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts')]
    (λ post '-[x], let 'xinj j _ := to_xsum (pctx_get K x.1.2) in trs j post -[x]).
```

**`tctx_oplace_sumany_sum`** — the sum place at the variant known to the specification (no discriminant read) *(typing/place_sum_any.v:478)*
```coq
Lemma tctx_oplace_sumany_sum {EL 𝔄l 𝔄} E L p n (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxOwnedPath K}
    (lts: hlist lty 𝔄l) i :
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (SumAnyLty EL lts)]
    +[p ◁ₗown{n} pctx_plug K (SumLty EL (sumany_tyl lts) i (lts +!! i))]
    (λ post '-[x], λ mask π, (∃ y, pctx_get K x.1.2 = pinj i y) ∧ post -[x] mask π).
```

**`lty_wf_to_sum_sumany`** — the well-formedness side condition of the join, by components *(typing/place_sum_any.v:115)*
```coq
Lemma lty_wf_to_sum_sumany s {EL 𝔄l} (lts: hlist lty 𝔄l) (tyl: typel 𝔄l) i :
  wp_view s = false →
  wp_uk s = UNone →
  (∀ j, Sized (𝔄l !!ₗ j)) →
  (∀ j, lty_no_open (lts +!! j)) →
  (∀ j, j ≠ i → lty_wfg (wpos_child s (uk_in (wp_uk s))) (lts +!! j)) →
  lty_wf_to s (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts).
```

**`lty_resolve_sumany`** — resolve an enum at any variant: a case on the variant of the criteria of the components *(typing/place_sum_any.v:949)*
```coq
Lemma lty_resolve_sumany {EL 𝔄l} E L (lts: hlist lty 𝔄l)
    (Φs: ∀ j: fin (length 𝔄l), ~~ (𝔄l !!ₗ j) → proph_asn → Prop) :
  (∀ j, lty_resolve E L (lts +!! j) (Φs j)) →
  lty_resolve E L (SumAnyLty EL lts) (λ x π, let 'xinj j y := to_xsum x in Φs j y π).
```

**`lty_wf_to_sum_sumany_uk`** — the same at any position where an enum at any variant may be (owned, inside the referent of a unique borrow, or that whole referent) *(typing/place_sum_any.v:101)*
```coq
Lemma lty_wf_to_sum_sumany_uk s {EL 𝔄l} (lts: hlist lty 𝔄l) (tyl: typel 𝔄l) i :
  wp_view s = false →
  (wp_uk s = UNone ∨ wp_uk s = UIn ∨ wp_uk s = URoot) →
  (∀ j, Sized (𝔄l !!ₗ j)) →
  (∀ j, lty_no_open (lts +!! j)) →
  (∀ j, j ≠ i → lty_wfg (wpos_child s (uk_in (wp_uk s))) (lts +!! j)) →
  lty_wf_to s (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts).
```

Below unique borrows (`typing/place_sum_any_deep.v`): the same for places rooted at a value (`p ◁ₗ pctx_plug K _`, `PctxNoShr K`), the enum strictly inside the referent of the innermost unique borrow (`Owned` mode) or that whole referent (`Uniq` mode, a switch of the body of the borrow); each rule is a ghost step of two program steps (`Seq Skip Skip`). The leaves of the components are unblocked after the case (`type_sumany_vplace_elim`), at the sum place. The case on the discriminant is `type_case_vplace_sumany_deep` (with the case rules, below).

**`type_sum_sumany_vplace_instr`** — (join) a sum place at variant `i` as an enum at any variant whose component `i` is its payload; the other components block only lifetimes (and have only opened keys) that the payload has; same receipts as the payload *(typing/place_sum_any_deep.v:353)*
```coq
Lemma type_sum_sumany_vplace_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) :
  lctx_lft_alive E L (pctx_lft K) →
  sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
  lty_wf_to (pctx_pos K) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
  lty_num_receipts (SumAnyLty EL lts) = lty_num_receipts (lts +!! i) →
  pat_blk_lfts (lty_pat (SumAnyLty EL lts)) ⊆ pat_blk_lfts (lty_pat (lts +!! i)) →
  pat_okeys (lty_pat (SumAnyLty EL lts)) ⊆ pat_okeys (lty_pat (lts +!! i)) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SumLty EL tyl i (lts +!! i))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SumAnyLty EL lts)])
    (λ post '-[x], post -[x]).
```

**`type_sum_sumany_vplace_skips_instr`** — (join) the same as an instruction of `k` more steps that pay up to `k` more receipts of the place (`lty_vnrc`); the other components may block lifetimes that the payload does not, included in `pctx_blft K` (`lty_blk_ok`), e.g. a path that did not reborrow joined with one that did *(typing/place_sum_any_deep.v:331)*
```coq
Lemma type_sum_sumany_vplace_skips_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) i (lts: hlist lty 𝔄l) k :
  lctx_lft_alive E L (pctx_lft K) →
  sumany_tyl lts = hlist_set tyl i (lty_fold (lts +!! i)) →
  lty_wf_to (pctx_pos K) (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
  lty_vnrc (pctx_plug K (SumAnyLty EL lts)) ≤ lty_vnrc (pctx_plug K (SumLty EL tyl i (lts +!! i))) +
    k →
  lty_blk_ok E L K (SumLty EL tyl i (lts +!! i)) (SumAnyLty EL lts) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SumLty EL tyl i (lts +!! i))]
    (skips k (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SumAnyLty EL lts)])
    (λ post '-[x], post -[x]).
```

**`lty_vnrc`** — the receipts of a place rooted at a value (the root pointer is not a level) *(typing/lpath.v:5580)*
```coq
Definition lty_vnrc {𝔄} (lt: lty 𝔄) : nat :=
  match lt with OwnPtrLty _ lt' => lty_num_receipts lt' 0 0 | lt' => lty_num_receipts lt' 0 0 end.
```

**`type_sumany_sum_vplace_instr`** — the sum place at the variant known to the specification (no discriminant read) *(typing/place_sum_any_deep.v:372)*
```coq
Lemma type_sumany_sum_vplace_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lts: hlist lty 𝔄l) j :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SumAnyLty EL lts)]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j))])
    (λ post '-[x], λ mask π, (∃ a, pctx_get K x.1 = pinj j a) ∧ post -[x] mask π).
```

**`type_sumany_vplace_elim`** — the case on the variant of the value (a ghost step): the continuation typed at the sum place at every variant *(typing/place_sum_any_deep.v:391)*
```coq
Lemma type_sumany_vplace_elim {EL 𝔄l 𝔄 𝔄l' ℭ} E L I (C: cctx ℭ) p (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (lts: hlist lty 𝔄l) (T: tctx 𝔄l') e trs :
  Closed [] e →
  lctx_lft_alive E L (pctx_lft K) →
  (∀ j, typed_body E L I C (p ◁ₗ pctx_plug K (SumLty EL (sumany_tyl lts) j (lts +!! j)) +:: T) e
    (trs j)) -∗
  typed_body E L I C
    (p ◁ₗ pctx_plug K (SumAnyLty EL lts) +:: T)
    (Seq Skip Skip;; e)
    (λ post '(x -:: xl), let 'xinj j _ := to_xsum (pctx_get K x.1) in trs j post (x -:: xl)).
```

**`type_fold_vplace_sumany_instr`** — fold an enum at any variant of leaves into the leaf *(typing/place_sum_any_deep.v:414)*
```coq
Lemma type_fold_vplace_sumany_instr {EL 𝔄l 𝔄} E L I p (K: pctx (enumₛ EL 𝔄l) 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (tyl: typel 𝔄l) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (enum_ty EL tyl))])
    (λ post '-[x], post -[x]).
```

Drop flags and maybe-moved places (`typing/drop_flag.v`, `typing/maybe_moved.v`, [design_docs/maybe-moved.md]): a drop flag is a bool local with a ghost name `φ` (true: initialized), whose element owns the token of `φ` at its value: all of it (unlinked) or half of it (linked: a maybe-moved leaf `MaybeMoved φ ty` holds the other half). A maybe-moved leaf is introduced from a known unlinked flag and the leaf of its value and eliminated with a linked flag of known value; a branch on the flag splits it into its two cases. It is resolved and forgotten as any place (`lty_forget`), and dropped by a conditional drop (`ECond`).

**`dflag_own`** — a flag element: the bool local, the token of `φ` at its value (whole if unlinked, half if linked), and the known value *(typing/drop_flag.v:42)*
```coq
Definition dflag_own (φ: dflag_id) (lk: bool) (o: option bool) (x: ~~ dflagₛ)
    (tid: thread_id) (v: val) : iProp Σ :=
  vplace_own (OwnPtrLty 1 (OfTy bool_ty)) x tid v ∗
  dflag_tok φ (if lk then 1/2 else 1)%Qp (dflag_val x) ∗
  ⌜if o is Some b then dflag_val x = b else True⌝.
```

**notation `"f ◁ᵇ{ φ , lk } o"`** — the flag `f` named `φ`, linked if `lk`, of known value `b` if `o = Some b` *(typing/drop_flag.v:49)*
```coq
Notation "f ◁ᵇ{ φ , lk } o" := (TCtx_sem dflagₛ f (dflag_own φ lk o))
  (at level 55, format "f  ◁ᵇ{ φ ,  lk }  o").
```

**notation `"f ◁ᵇ{ φ } b"`** — an unlinked flag known to be `b` *(typing/drop_flag.v:52)*
```coq
Notation "f ◁ᵇ{ φ } b" := (TCtx_sem dflagₛ f (dflag_own φ false (Some b)))
  (at level 55, format "f  ◁ᵇ{ φ }  b").
```

**`typed_body_dflag_new`** — a bool local becomes a flag with a new name, at the same value *(typing/drop_flag.v:95)*
```coq
Lemma typed_body_dflag_new {𝔄l ℭ} E L I (C: cctx ℭ) f (T: tctx 𝔄l) e tr :
  (∀ φ, ⊢ typed_body E L I C (f ◁ᵇ{φ, false} None +:: T) e tr) →
  ⊢ typed_body E L I C
      (f ◁ₗown{1} OfTy bool_ty +:: T)
      e
      tr.
```

**`tctx_dflag_abandon`** — a flag is a bool local again *(typing/drop_flag.v:106)*
```coq
Lemma tctx_dflag_abandon E L f φ lk o :
  tctx_incl E L
    +[f ◁ᵇ{φ, lk} o]
    +[f ◁ₗown{1} OfTy bool_ty]
    (λ post '-[x], post -[x]).
```

**`tctx_dflag_weaken`** — forget the known value; give up the whole token for half of it *(typing/drop_flag.v:128)*
```coq
Lemma tctx_dflag_weaken E L f φ lk lk' o o' :
  (lk = false ∨ lk' = true) →
  (o' = None ∨ o' = o) →
  tctx_incl E L
    +[f ◁ᵇ{φ, lk} o]
    +[f ◁ᵇ{φ, lk'} o']
    (λ post '-[x], post -[x]).
```

**`tctx_dflag_known`** — the known value in the transformer *(typing/drop_flag.v:139)*
```coq
Lemma tctx_dflag_known E L f φ lk b :
  tctx_incl E L
    +[f ◁ᵇ{φ, lk} Some b]
    +[f ◁ᵇ{φ, lk} Some b]
    (λ post '-[x], λ mask π, dflag_val x = b → post -[x] mask π).
```

**`type_dflag_read_instr`** — read the flag *(typing/drop_flag.v:153)*
```coq
Lemma type_dflag_read_instr E L I f φ lk o :
  typed_instr E L I
    +[f ◁ᵇ{φ, lk} o]
    (!ᶜ{syn_mty boolₛ} (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f))
    (λ v, +[v ◁ᵥ bool_ty; f ◁ᵇ{φ, lk} o])
    (λ post '-[x], post -[dflag_val x; x]).
```

**`type_dflag_write_instr`** — set an unlinked flag to a constant *(typing/drop_flag.v:174)*
```coq
Lemma type_dflag_write_instr E L I f φ o (b: bool) :
  typed_instr E L I
    +[f ◁ᵇ{φ, false} o]
    (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f <-{syn_mty boolₛ} (MLitV (VBool b)))
    (λ _, +[f ◁ᵇ{φ} b])
    (λ post '-[x], post -[dflag_set x b]).
```

**`type_if_dflag`** — branch on the flag: its value is known in each branch *(typing/drop_flag.v:236)*
```coq
Lemma type_if_dflag {𝔄l ℭ} E L I (C: cctx ℭ) f φ lk o (T: tctx 𝔄l) e1 e2 tr1 tr2 :
  ⊢ typed_body E L I C (f ◁ᵇ{φ, lk} Some true +:: T) e1 tr1 -∗
    typed_body E L I C (f ◁ᵇ{φ, lk} Some false +:: T) e2 tr2 -∗
    typed_body E L I C
      (f ◁ᵇ{φ, lk} o +:: T)
      (if: !ᶜ{syn_mty boolₛ} (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f) then e1 else e2)
      (λ post '(x -:: xl), if dflag_val x then tr1 post (x -:: xl) else tr2 post (x -:: xl)).
```

**`type_if_dflag_known`** — branch on a flag whose value is known: only the live branch is typed *(typing/drop_flag.v:254)*
```coq
Lemma type_if_dflag_known {𝔄l ℭ} E L I (C: cctx ℭ) f φ lk (b: bool) (T: tctx 𝔄l) e1 e2 tr :
  ⊢ typed_body E L I C (f ◁ᵇ{φ, lk} Some b +:: T) (if b then e1 else e2) tr -∗
    typed_body E L I C
      (f ◁ᵇ{φ, lk} Some b +:: T)
      (if: !ᶜ{syn_mty boolₛ} (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f) then e1 else e2)
      tr.
```

**`tctx_maybe_moved_intro`** — (ghost) a known unlinked flag and the leaf of its value give a maybe-moved leaf at any owned path; the flag is linked *(typing/maybe_moved.v:57)*
```coq
Lemma tctx_maybe_moved_intro {𝔅 𝔄} E L f φ (b: bool) p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
    (ty: type 𝔅) :
  lty_wf_to (pctx_pos (POwn n K)) (if b then OfTy ty else Moved ty) (MaybeMoved φ ty) →
  tctx_incl E L
    +[f ◁ᵇ{φ} b; p ◁ₗown{n} pctx_plug K (if b then OfTy ty else Moved ty)]
    +[f ◁ᵇ{φ, true} Some b; p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)]
    (λ post '-[a; x], post -[a; x]).
```

**`tctx_maybe_moved_elim`** — (ghost) a linked flag of known value turns a maybe-moved leaf back into the leaf of that value; the flag is unlinked *(typing/maybe_moved.v:113)*
```coq
Lemma tctx_maybe_moved_elim {𝔅 𝔄} E L f φ (b: bool) p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
    (ty: type 𝔅) :
  tctx_incl E L
    +[f ◁ᵇ{φ, true} Some b; p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty)]
    +[f ◁ᵇ{φ} b; p ◁ₗown{n} pctx_plug K (if b then OfTy ty else Moved ty)]
    (λ post '-[a; x], post -[a; x]).
```

**`type_if_maybe_moved`** — branch on the flag of a maybe-moved leaf: the leaf in each case *(typing/maybe_moved.v:138)*
```coq
Lemma type_if_maybe_moved {𝔅 𝔄 𝔄l ℭ} E L I (C: cctx ℭ) f φ p n (K: pctx 𝔅 𝔄)
    `{!PctxOwnedPath K} (ty: type 𝔅) (T: tctx 𝔄l) e1 e2 tr1 tr2 :
  ⊢ typed_body E L I C (f ◁ᵇ{φ} true +:: p ◁ₗown{n} pctx_plug K (OfTy ty) +:: T) e1 tr1 -∗
    typed_body E L I C (f ◁ᵇ{φ} false +:: p ◁ₗown{n} pctx_plug K (Moved ty) +:: T) e2 tr2 -∗
    typed_body E L I C
      (f ◁ᵇ{φ, true} None +:: p ◁ₗown{n} pctx_plug K (MaybeMoved φ ty) +:: T)
      (if: !ᶜ{syn_mty boolₛ} (pctx_vexpr (PLocal 1 (PHole (𝔅:=boolₛ))) f) then e1 else e2)
      (λ post '(a -:: x -:: xl), if dflag_val a then tr1 post (a -:: x -:: xl)
                                  else tr2 post (a -:: x -:: xl)).
```

### Owned slice places (indexing)

An array place `OfTy (array_ty n ty)` is viewed as a slice (`AsSliceLty n ty (SliceLty ty)`), split at a path or a constant (`ConcatLty`), and a part of one element is viewed as an array of one element (`ArrayLty 1`), whose element is then a hole for the generic place rules. The rules are those below unique borrows (`type_vplace_asslice_*_instr`, `type_vplace_slice_*_instr`, section "Indexing below a unique borrow of an array"), at any hole (below a shared reference a change of the view), owned or not (an instruction `Seq Skip Skip` each); the place value does not change.

### Shared slice places (indexing)

Below a shared reference the place types of the referent are a view: `lty_vin` records the facts of the slice places (split points in bounds, a path's value a `usize`, the fold equations `pctx_feq`). The shared view of a slice node is that of its elements (`node_view`, `slice_view`), so the slice steps are pushed through by `shr_pctx_view`. The rules are pure changes of the view of the root `p ◁ₗ ShrLty (K[lt]) κ`, at any hole of `K`.

**`lty_vin`** — the variants and slice facts of a view *(typing/ltype.v:1012)*
```coq
Fixpoint lty_vin {𝔄} (lt: lty 𝔄) : ~~𝔄 → Prop :=
  match lt in lty 𝔄 return ~~𝔄 → Prop with
  | OfTy _ | UniqBlocked _ _ | OfRes _ | Moved _ | DropBlocked _ _
  | MaybeMoved _ _ => λ _, True
  | ShrBlocked lt _ => lty_vin lt
  | UniqLty lt _ | ResUniqLty lt _ => λ x, lty_vin lt (uniq_bor_current x)
  | OwnPtrLty _ lt => λ x, lty_vin lt x.2
  | GStructLty _ _ lts => λ x,
      (fix go {𝔅l} (lts: hlist lty 𝔅l) : plist (~~) 𝔅l → Prop :=
         match lts with
         | +[] => λ _, True
         | lt +:: lts' => λ xs, lty_vin lt (phd xs) ∧ go lts' (ptl xs)
         end) _ lts x
  | SumLty _ _ i lt => λ x,
      match psum_proj i x with Some y => lty_vin lt y | None => False end
  | ShrLty lt _ => λ x, lty_vin lt (snd x)
  | SliceLty lt => λ xs, Forall (lty_vin lt) xs
  | SliceAtLty lt px lt_x => λ xs, px_ok px ∧ px_len px 0 < length xs ∧
      lty_fold lt_x = lty_fold lt ∧ ∀ j x, xs !! j = Some x → if decide (j = px_len px 0) then lty_vin lt_x x else lty_vin lt x
  | ArrayLty n lt => λ xs, length xs = n ∧ Forall (lty_vin lt) xs
  | ConcatLty l r px => λ xs, px_ok px ∧ px_len px (length xs) ≤ length xs ∧ lty_fold l = lty_fold r ∧
      lty_vin l (take (px_len px (length xs)) xs) ∧ lty_vin r (drop (px_len px (length xs)) xs)
  | AsSliceLty n ty lt => λ xs, lty_fold lt = slice_ty ty ∧ lty_vin lt (array_to_list xs)
  (* An unfolded union below a shared reference: the valid fields are valid entries, at
     which the value is in their place types (the referent does not change); the other
     fields may be valid or not. *)
  | UnionLty _ _ lts => λ x,
      (fix go {𝔅l} (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l) : plist (λ 𝔅, option (~~𝔅)) 𝔅l → Prop :=
         match lts with
         | +[] => λ _, True
         | ol +:: lts' => λ xs,
             match ol, phd xs with
             | Some lt, Some y => lty_vin lt y
             | Some _, None => False
             | None, _ => True
             end ∧ go lts' (ptl xs)
         end) _ lts x.2
  (* A part of a slice place seen as an array: nonempty, of sized elements (the guard of its
     bytes is made from those of its elements, [shr_view_array_of_elems] of [place_pshr.v]). *)
  | @AsArrayLty 𝔄' k _ ty w lt => λ xs, 0 < k ∧ syn_sized 𝔄' ∧ length xs = k ∧
      lty_fold lt = array_ty k ty ∧ lty_vin lt (parray_set k w xs)
  (* No opened node below a shared reference, nor an enum at any variant (owned positions
     only). *)
  | OpenedLty _ _ _ _ | SumAnyLty _ _ => λ _, False
  end.
```

**`pctx_feq`** — the fold equations of the slice steps of a context, with its hole *(typing/place_pshr.v:392)*
```coq
Fixpoint pctx_feq {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lty 𝔅 → Prop :=
  match K in pctx 𝔅 𝔄 return lty 𝔅 → Prop with
  | PHole => λ _, True
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K | PShr _ K
  | PResUniq _ K | PElem _ K | POpened _ _ _ K => λ lt, pctx_feq K lt
  | PConcatL K r _ => λ lt, lty_fold (pctx_plug K lt) = lty_fold r ∧ pctx_feq K lt
  | PConcatR l K _ => λ lt, lty_fold l = lty_fold (pctx_plug K lt) ∧ pctx_feq K lt
  | PAsSlice _ ty K => λ lt, lty_fold (pctx_plug K lt) = slice_ty ty ∧ pctx_feq K lt
  | PAsArray k ty _ K => λ lt, lty_fold (pctx_plug K lt) = array_ty k ty ∧ pctx_feq K lt
  | PSliceAt lt0 _ _ K => λ lt, lty_fold (pctx_plug K lt) = lty_fold lt0 ∧ pctx_feq K lt
  end.
```

**`tctx_vplace_shr_split_path`** — split a viewed slice at a path `p ◁ᵥ usize` (consumed; precondition: in bounds) *(typing/place_slice.v:704)*
```coq
Lemma tctx_vplace_shr_split_path {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) pi :
  tctx_incl E L
    +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ; pi ◁ᵥ int_ty usize]
    +[p ◁ₗ ShrLty
      (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi))) κ]
    (λ post '-[a; i], λ mask π, Z.to_nat i ≤ length (pctx_get K a.1.2) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
```

**`tctx_vplace_shr_split_const`** — split a viewed slice at a constant (precondition: in bounds) *(typing/place_slice.v:729)*
```coq
Lemma tctx_vplace_shr_split_const {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) k :
  tctx_incl E L
    +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
    +[p ◁ₗ ShrLty
      (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k))) κ]
    (λ post '-[a], λ mask π, k ≤ length (pctx_get K a.1.2) ∧ post -[a] mask π).
```

**`tctx_vplace_shr_split_end`** — split a viewed slice before its last `k` elements (`EndLength k`), at a chain of parts of the root of the view (precondition: `k ≤ len`) *(typing/place_slice.v:750)*
```coq
Lemma tctx_vplace_shr_split_end {𝔄} E L p κ (K: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
  pctx_concats K →
  tctx_incl E L
    +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
    +[p ◁ₗ ShrLty (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (EndLength k)))
      κ]
    (λ post '-[a], λ mask π, k ≤ length (pctx_get K a.1.2) ∧ post -[a] mask π).
```

**`tctx_vplace_shr_join_path`** — join a split at a path, giving back `p ◁ᵥ usize` *(typing/place_slice.v:773)*
```coq
Lemma tctx_vplace_shr_join_path {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) pi :
  tctx_incl E L
    +[p ◁ₗ ShrLty
      (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi))) κ]
    +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ; pi ◁ᵥ int_ty usize]
    (λ post '-[a], post -[a; Z.of_nat (px_len (VariableLength pi) 0)]).
```

**`tctx_vplace_shr_join_const`** — join a split at a constant *(typing/place_slice.v:795)*
```coq
Lemma tctx_vplace_shr_join_const {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) k :
  tctx_incl E L
    +[p ◁ₗ ShrLty
      (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (ConstLength k))) κ]
    +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
    (λ post '-[a], post -[a]).
```

**`tctx_vplace_shr_join_end`** — join a split at `EndLength k` *(typing/place_slice.v:805)*
```coq
Lemma tctx_vplace_shr_join_end {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) k :
  tctx_incl E L
    +[p ◁ₗ ShrLty (pctx_plug K (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (EndLength k)))
      κ]
    +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
    (λ post '-[a], post -[a]).
```

**`tctx_vplace_shr_subslice_to_array`** — a viewed slice of length `k` as an array of `k` elements *(typing/place_slice.v:817)*
```coq
Lemma tctx_vplace_shr_subslice_to_array {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) k :
  tctx_incl E L
    +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
    +[p ◁ₗ ShrLty (pctx_plug K (ArrayLty k (OfTy ty))) κ]
    (λ post '-[a], λ mask π, length (pctx_get K a.1.2) = k ∧ post -[a] mask π).
```

**`tctx_vplace_shr_array_to_subslice`** — … and back (unconditional) *(typing/place_slice.v:835)*
```coq
Lemma tctx_vplace_shr_array_to_subslice {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) k :
  tctx_incl E L
    +[p ◁ₗ ShrLty (pctx_plug K (ArrayLty k (OfTy ty))) κ]
    +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
    (λ post '-[a], post -[a]).
```

**`tctx_vplace_shr_slice_to_ofty`** — a viewed slice of folded elements as a leaf of the slice type, at any slice-typed hole of the view, e.g. a part of a split slice (a leaf part, unconditional) *(typing/place_slice.v:857)*
```coq
Lemma tctx_vplace_shr_slice_to_ofty {𝔄 𝔅} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) :
  tctx_incl E L
    +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
    +[p ◁ₗ ShrLty (pctx_plug K (OfTy (slice_ty ty))) κ]
    (λ post '-[a], post -[a]).
```

**`tctx_vplace_shr_ofty_to_slice`** — … and back (not in the referent of a resolved unique borrow, `wp_res`) *(typing/place_slice.v:868)*
```coq
Lemma tctx_vplace_shr_ofty_to_slice {𝔄 𝔅} `{!Sized 𝔄} E L p κ (K: pctx (sliceₛ 𝔄) 𝔅) (ty: type 𝔄) :
  wp_res (pctx_pos (PShr κ K)) = false →
  tctx_incl E L
    +[p ◁ₗ ShrLty (pctx_plug K (OfTy (slice_ty ty))) κ]
    +[p ◁ₗ ShrLty (pctx_plug K (SliceLty (OfTy ty))) κ]
    (λ post '-[a], post -[a]).
```

**`tctx_shr_to_view`** — a shared reference `&shr{α} (lty_fold lt)` viewed as `ShrLty lt α` (precondition: its referent of the variants and slice facts of `lt`, `lty_vin`), e.g. the new reference of a share of a place as a whole, viewed by the structure of the place (enum variants, split slices) *(typing/place_shrblk_conv.v:360)*
```coq
Lemma tctx_shr_to_view {𝔄} E L p α (lt: lty 𝔄) :
  (∀ e mm, lty_num_receipts lt e mm ≤ lty_num_receipts (OfTy (lty_fold lt)) e mm) →
  lty_wf_to (pctx_pos (PShr α (PHole (𝔅:=𝔄)))) (OfTy (lty_fold lt)) lt →
  tctx_incl E L
    +[p ◁ᵥ shr_ty α (lty_fold lt)]
    +[p ◁ₗ ShrLty lt α]
    (λ post '-[x], λ mask π, lty_vin lt x.2 ∧ post -[(x, [])] mask π).
```

### Indexing below a unique borrow of an array

A unique borrow of `[T; n]` is indexed through the slice place of its referent: the referent is unfolded below the borrow (the body is switched, `cpd_unfold_uniq`), its slice place is split and converted below the borrow (the node of the compound body is switched, `cpd_rebody`), and the generic place rules reach an element through `PUniq κ (PAsSlice n ty …)`, at any depth (`lty_uok`). The fold equations of the slice place are part of the well-formedness (`lty_uknode`); the `Uniq` interpretation of a compound place records those of its node (`lty_ufeq`).

**`pctx_concats`** — a path of concatenation steps only, whose other parts are slice-shaped (the sub-slice of the rules below a unique borrow is at its hole) *(typing/place_slice.v:36)*
```coq
Fixpoint pctx_concats {𝔅 𝔄} (Ks: pctx 𝔅 𝔄) : Prop :=
  match Ks with
  | PHole => True
  | PConcatL Ks r _ => lty_sshape r ∧ pctx_concats Ks
  | PConcatR l Ks _ => lty_sshape l ∧ pctx_concats Ks
  | _ => False
  end.
```

**`lty_ufeq`** — the facts recorded by the `Uniq` interpretation of a compound place (the fold equations of `AsSliceLty`) *(typing/ltype.v:986)*
```coq
Definition lty_ufeq {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | AsSliceLty _ _ _ | SliceLty _ | ArrayLty _ _ | ConcatLty _ _ _ | AsArrayLty _ _ _ _
  | SliceAtLty _ _ _ => lty_feq lt
  | GStructLty _ u _ => if u then lty_feq lt else True
  | _ => True
  end.
```

**`type_unfold_vplace_asslice_instr`** — an array as the slice place of its elements, in any mode (also below a unique borrow) *(typing/place_view.v:598)*
```coq
Lemma type_unfold_vplace_asslice_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅)
    `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (OfTy (array_ty n ty))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty (OfTy ty)))])
    (λ post '-[x], post -[x]).
```

**`type_fold_vplace_asslice_instr`** — … and back *(typing/place_view.v:610)*
```coq
Lemma type_fold_vplace_asslice_instr {𝔄 𝔅} E L I p n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅)
    `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔄) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty (OfTy ty)))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (OfTy (array_ty n ty))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_asslice_split_path_instr`** — at the slice place of an array at any hole (below a shared reference a change of the view; below any number of unique borrows, at any depth; in `Uniq` mode at the whole referent of a borrow, in `Owned` mode otherwise, `vhole_conv`): split at a path `p ◁ᵥ usize` (consumed; precondition: in bounds); also `_split_const_`, `_join_path_`, `_join_const_`, `_subslice_to_array_`, `_array_to_subslice_` *(typing/place_proj_cases.v:831)*
```coq
Lemma type_vplace_asslice_split_path_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
  let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
  let lt' := AsSliceLty n ty
    (pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi))) in
  pctx_concats Ks →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a; i], λ mask π,
      Z.to_nat i ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
```

**`type_vplace_asslice_subslice_to_asarray_instr`** — at the slice place of an array at any hole: a nonempty sub-slice of `k` elements (at the hole of a path of concatenation steps, `pctx_concats`) as the array of its elements, itself as the slice place of its elements (`AsArrayLty k ty w (AsSliceLty k ty (SliceLty ty))`; precondition: its length is `k`) *(typing/place_proj_cases.v:1226)*
```coq
Lemma type_vplace_asslice_subslice_to_asarray_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k `{!ArrayLen k} (w: ~~(arrayₛ k 𝔄)) :
  let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
  let lt' := AsSliceLty n ty
    (pctx_plug Ks (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty))))) in
  0 < k →
  pctx_concats Ks →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a], λ mask π,
      length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
```

**`type_vplace_asslice_asarray_to_subslice_instr`** — … and back (unconditional) *(typing/place_proj_cases.v:1287)*
```coq
Lemma type_vplace_asslice_asarray_to_subslice_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k `{!ArrayLen k} (w: ~~(arrayₛ k 𝔄)) :
  let lt := AsSliceLty n ty
    (pctx_plug Ks (AsArrayLty k ty w (AsSliceLty k ty (SliceLty (OfTy ty))))) in
  let lt' := AsSliceLty n ty (pctx_plug Ks (SliceLty (OfTy ty))) in
  0 < k →
  pctx_concats Ks →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a], post -[a]).
```

**`type_vplace_slice_split_path_instr`** — the same at a slice-typed hole that is not a part of a slice place (`pctx_hnsl K`): the referent of a unique borrow of a slice (root `K = PUniq κ PHole` or nested), the pointee of a box of a slice (`POwn n PHole`), the tail of a struct with a slice tail (`vhole_conv_concats`); also `_split_const_`, `_join_path_`, `_join_const_`, `_subslice_to_array_`, `_array_to_subslice_` *(typing/place_proj_cases.v:1749)*
```coq
Lemma type_vplace_slice_split_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) pi :
  let lt := pctx_plug Ks (SliceLty (OfTy ty)) in
  let lt' := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (VariableLength pi))
    in
  pctx_hnsl K →
  pctx_concats Ks →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a; i], λ mask π,
      Z.to_nat i ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
```

**`type_vplace_slice_split_end_instr`** — the same split before the last `k` elements (`EndLength k`), at a position with the metadata of the slice (`wp_meta (pctx_pos K)`; precondition: `k ≤ len`); also `type_vplace_slice_join_end_instr` (its join) *(typing/place_proj_cases.v:1856)*
```coq
Lemma type_vplace_slice_split_end_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) k :
  let lt := pctx_plug Ks (SliceLty (OfTy ty)) in
  let lt' := pctx_plug Ks (ConcatLty (SliceLty (OfTy ty)) (SliceLty (OfTy ty)) (EndLength k)) in
  pctx_hnsl K →
  pctx_concats Ks →
  wp_meta (pctx_pos K) = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧ post -[a] mask π).
```

**`type_vplace_asslice_split_path_elem_instr`** — `type_vplace_asslice_split_path_instr` for a uniform slice place of any element place type `lte` without blocked leaves (`pat_blk_lfts`) and receipts (`lty_ncol`; the parts would hold the receipts of the columns twice); also `_split_const_`, `_join_path_`, `_join_const_` (the joins need no `lty_ncol`) *(typing/place_proj_cases.v:610)*
```coq
Lemma type_vplace_asslice_split_path_elem_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) pi :
  let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
  let lt' := AsSliceLty n ty
    (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi))) in
  pat_blk_lfts (lty_pat lte) = [] →
  (∀ e mm, lty_ncol lte e mm = 0) →
  pctx_concats Ks →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a; i], λ mask π,
      Z.to_nat i ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
```

**`type_vplace_asslice_subslice_to_array_elem_instr`** — at the slice place of an array: a sub-slice of a uniform slice place of elements `lte` (`lty_colok`, without blocked leaves and receipts) as the array place `ArrayLty k lte` of its elements (precondition: its length is `k`); also `type_vplace_asslice_array_to_subslice_elem_instr` (back, with the same precondition: the refinements agree only at the length `k`) *(typing/place_proj_cases.v:1059)*
```coq
Lemma type_vplace_asslice_subslice_to_array_elem_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) k :
  let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
  let lt' := AsSliceLty n ty (pctx_plug Ks (ArrayLty k lte)) in
  lty_colok false lte = true →
  (∀ e mm, lty_ncol lte e mm = 0) →
  pat_blk_lfts (lty_pat lte) = [] →
  pctx_concats Ks →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a], λ mask π,
      length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
```

**`type_vplace_slice_split_path_elem_instr`** — `type_vplace_slice_split_path_instr` for a uniform slice place of any element place type `lte` without blocked leaves and receipts; also `_split_const_`, `_split_end_`, `_join_path_`, `_join_const_`, `_join_end_` *(typing/place_proj_cases.v:1427)*
```coq
Lemma type_vplace_slice_split_path_elem_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
  let lt := pctx_plug Ks (SliceLty lte) in
  let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
  pat_blk_lfts (lty_pat lte) = [] →
  (∀ e mm, lty_ncol lte e mm = 0) →
  pctx_hnsl K →
  pctx_concats Ks →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a; i], λ mask π,
      Z.to_nat i ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
```

**`type_vplace_slice_subslice_to_array_elem_instr`** — `type_vplace_slice_subslice_to_array_instr` for a uniform slice place of elements `lte` (`lty_colok`, without blocked leaves and receipts; precondition: its length is `k`); also `type_vplace_slice_array_to_subslice_elem_instr` (back, with the same precondition) *(typing/place_proj_cases.v:2021)*
```coq
Lemma type_vplace_slice_subslice_to_array_elem_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
  let lt := pctx_plug Ks (SliceLty lte) in
  let lt' := pctx_plug Ks (ArrayLty k lte) in
  lty_colok false lte = true →
  (∀ e mm, lty_ncol lte e mm = 0) →
  pat_blk_lfts (lty_pat lte) = [] →
  pctx_hnsl K →
  pctx_concats Ks →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
```

**`tctx_unfold_oplace_slice_struct`** — the elements of an owned slice place (at a slice-typed hole of an owned path, `pctx_hnsl K`) unfolded into the structs of their fields: `SliceLty (OfTy (struct_ty L tyl))` to `SliceLty (StructLty L (hmap OfTy tyl))`; also `tctx_fold_oplace_slice_struct` (back) *(typing/slice_elem_place.v:435)*
```coq
Lemma tctx_unfold_oplace_slice_struct {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L p n Lay
    (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) :
  pctx_hnsl K →
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))]
    +[p ◁ₗown{n} pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))]
    (λ post '-[x], post -[x]).
```

**`type_vplace_slice_unfold_struct_instr`** — the same at a slice-typed hole of any context that is not a part of a slice place (`pctx_hnsl K`; below a shared reference a change of the view; in `Uniq` mode at the whole referent of a unique borrow, the refinement changing for one of the same denotation, `rfn_conv`) *(typing/slice_elem_place.v:476)*
```coq
Lemma type_vplace_slice_unfold_struct_instr {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p Lay
    (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
  pctx_hnsl K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_slice_fold_struct_instr`** — … and back *(typing/slice_elem_place.v:485)*
```coq
Lemma type_vplace_slice_fold_struct_instr {𝔄l 𝔄} E L I p Lay
    (K: pctx (sliceₛ (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
  pctx_hnsl K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty (OfTy (struct_ty Lay tyl)))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_asslice_unfold_struct_instr`** — the same at the slice place of an array at any hole: `AsSliceLty n (struct_ty L tyl) (SliceLty (OfTy (struct_ty L tyl)))` to `AsSliceLty n (struct_ty L tyl) (SliceLty (StructLty L (hmap OfTy tyl)))` *(typing/slice_elem_place.v:521)*
```coq
Lemma type_vplace_asslice_unfold_struct_instr {𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p n `{!ArrayLen n}
    Lay
    (K: pctx (arrayₛ n (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl) (SliceLty (OfTy (struct_ty Lay tyl))))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl)
      (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_asslice_fold_struct_instr`** — … and back *(typing/slice_elem_place.v:532)*
```coq
Lemma type_vplace_asslice_fold_struct_instr {𝔄l 𝔄} E L I p n `{!ArrayLen n} Lay
    (K: pctx (arrayₛ n (structₛ Lay 𝔄l)) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl)
      (SliceLty (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))]
    (Seq Skip Skip)
    (const
      +[p ◁ₗ pctx_plug K (AsSliceLty n (struct_ty Lay tyl) (SliceLty (OfTy (struct_ty Lay tyl))))])
    (λ post '-[x], post -[x]).
```

**`pctx_fields`** — the positions inside an element of a uniform slice place reached by the fields of structs without an unsized tail *(typing/slice_elem_place.v:28)*
```coq
Fixpoint pctx_fields {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | GPField _ u _ K _ => negb u && pctx_fields K
  | _ => false
  end.
```

**`tctx_unfold_oplace_slice_struct_at`** — the elements' structs unfolded at a position `Ke` inside every element (`pctx_fields Ke`, the element without blocked leaves): `SliceLty (pctx_plug Ke (OfTy (struct_ty L tyl)))` to `SliceLty (pctx_plug Ke (StructLty L (hmap OfTy tyl)))`, at a slice-typed hole of an owned path; also `tctx_fold_oplace_slice_struct_at` (back) *(typing/slice_elem_place.v:417)*
```coq
Lemma tctx_unfold_oplace_slice_struct_at {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} E L p n Lay
    (Ke: pctx (structₛ Lay 𝔄l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxOwnedPath K} (tyl: typel 𝔄l) :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (struct_ty Lay tyl)))) = [] →
  pctx_hnsl K →
  tctx_incl E L
    +[p ◁ₗown{n} pctx_plug K (SliceLty (pctx_plug Ke (OfTy (struct_ty Lay tyl))))]
    +[p ◁ₗown{n} pctx_plug K (SliceLty (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))]
    (λ post '-[x], post -[x]).
```

**`type_vplace_slice_unfold_struct_at_instr`** — the same at a slice-typed hole of any context that is not a part of a slice place (`pctx_hnsl K`); also `type_vplace_slice_fold_struct_at_instr` (back) *(typing/slice_elem_place.v:452)*
```coq
Lemma type_vplace_slice_unfold_struct_at_instr {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L I p
    Lay
    (Ke: pctx (structₛ Lay 𝔄l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
    (tyl: typel 𝔄l) :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (struct_ty Lay tyl)))) = [] →
  pctx_hnsl K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (struct_ty Lay tyl))))]
    (Seq Skip Skip)
    (const
      +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_slice_unfold_own_at_instr`** — the boxes at a position `Ke` of every element unfolded at once (`pctx_fields Ke`): `SliceLty (pctx_plug Ke (OfTy (own_ty n ty)))` to `SliceLty (pctx_plug Ke (OwnPtrLty n (OfTy ty)))`, value unchanged, at the whole referent of a unique borrow, at the pointee of a box there, or at the unsized tail of the referent (`pctx_uend K = None → pctx_hmode K 0 = 1 ∨ (pctx_hmode K 0 = 0 ∧ pctx_vfat K = true)`: the boxes of the elements at `Owned 0` or `Owned 1`, at `Owned 0` only at a fat position); also `tctx_unfold_oplace_slice_own_at` (in `Owned` mode at the pointee of the root box, `pctx_mode K 1 = 1`) *(typing/slice_box_place.v:395)*
```coq
Lemma type_vplace_slice_unfold_own_at_instr {𝔇 𝔅 𝔄} `{!Sized 𝔅} E L I p n (Ke: pctx (boxₛ 𝔇) 𝔅)
    (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔇) :
  syn_sized 𝔇 ∨ syn_kind 𝔇 ≠ MKThin →
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (own_ty n ty)))) = [] →
  pctx_hnsl K →
  (pctx_uend K = None → pctx_hmode K 0 = 1%nat ∨ (pctx_hmode K 0 = 0%nat ∧ pctx_vfat K = true)) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (own_ty n ty))))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OwnPtrLty n (OfTy ty))))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_slice_fold_own_at_instr`** — the boxes folded back, at a slice-typed hole of any context that is not a part of a slice place; also `tctx_fold_oplace_slice_own_at` *(typing/slice_box_place.v:411)*
```coq
Lemma type_vplace_slice_fold_own_at_instr {𝔇 𝔅 𝔄} `{!Sized 𝔅} E L I p n (Ke: pctx (boxₛ 𝔇) 𝔅)
    (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔇) :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OwnPtrLty n (OfTy ty)))) = [] →
  pctx_hnsl K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OwnPtrLty n (OfTy ty))))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (own_ty n ty))))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_asslice_unfold_own_at_instr`** — the column box unfold at the slice place `AsSliceLty n aty _` of an array (`pctx_fields Ke`; at the whole referent of a unique borrow, or `pctx_hmode K 0 = 1`); also `type_vplace_asslice_fold_own_at_instr` (back) *(typing/slice_box_arr.v:105)*
```coq
Lemma type_vplace_asslice_unfold_own_at_instr {𝔇 𝔅 𝔄} E L I p n `{!ArrayLen n} (aty: type 𝔅) m
    (Ke: pctx (boxₛ 𝔇) 𝔅) (K: pctx (arrayₛ n 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (ty: type 𝔇) :
  syn_sized 𝔇 ∨ syn_kind 𝔇 ≠ MKThin →
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (own_ty m ty)))) = [] →
  (pctx_uend K = None → pctx_hmode K 0 = 1%nat) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy (own_ty m ty)))))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OwnPtrLty m (OfTy ty)))))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_slice_uniq_unfold_instr`** — the unique borrows at a position `Ke` of every element unfolded at once (`pctx_fields Ke`): `SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty)))` to `SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ'))`, value unchanged, at the whole referent of a unique borrow (`is_Some (pctx_uend K)`), `κ'` alive; the receipts of the nodes paid by `skips max_usize`, one package per element *(typing/slice_uniq_col.v:371)*
```coq
Lemma type_vplace_slice_uniq_unfold_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p (K: pctx (sliceₛ 𝔄) 𝔅)
    `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) = [] →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L κ' →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))))]
    (skips max_usize (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')))])
    (λ post '-[a], post -[a]).
```

**`type_vplace_slice_uniq_fold_instr`** — the unique borrows folded back at once: the depths and the index of the value of each element's borrow change (`fold_rel`) *(typing/slice_uniq_col.v:636)*
```coq
Lemma type_vplace_slice_uniq_fold_instr {𝔄 𝔅 𝔇} E L I p (K: pctx (sliceₛ 𝔄) 𝔅)
    `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) = [] →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))))])
    (λ post '-[x], λ mask π, ∀ ys', Forall2 (fold_rel Ke) (pctx_get K x.1) ys' →
      post -[(pctx_set K x.1 ys', x.2)] mask π).
```

**`type_vplace_slice_uniq_unfold_own_instr`** — the same unfold at a slice-typed hole in `Owned` mode (`pctx_ltail K = true`: the pointee of a box, e.g. `&mut Box<[(&mut T, U)]>`); two packages per element paid by `skips (max_usize * 2)` (the receipts of the nodes and the credits for the laters of the ghost ownership of the leaves) *(typing/slice_uniq_col.v:811)*
```coq
Lemma type_vplace_slice_uniq_unfold_own_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p (K: pctx (sliceₛ 𝔄) 𝔅)
    `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) = [] →
  pctx_hnsl K →
  pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L κ' →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))))]
    (skips (max_usize * 2) (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')))])
    (λ post '-[a], post -[a]).
```

**`type_vplace_slice_uniq_fold_own_instr`** — the fold back in `Owned` mode (`pctx_ltail K = true`) *(typing/slice_uniq_col.v:890)*
```coq
Lemma type_vplace_slice_uniq_fold_own_instr {𝔄 𝔅 𝔇} E L I p (K: pctx (sliceₛ 𝔄) 𝔅)
    `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) κ' :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (&uniq{κ'} ty)))) = [] →
  pctx_hnsl K →
  pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqLty (OfTy ty) κ')))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (&uniq{κ'} ty))))])
    (λ post '-[x], λ mask π, ∀ ys', Forall2 (fold_rel Ke) (pctx_get K x.1) ys' →
      post -[(pctx_set K x.1 ys', x.2)] mask π).
```

**`fold_rel`** — the value of an element after the fold of its unique borrow at `Ke`: the depths and the index of the value of the borrow changed *(typing/slice_uniq_col.v:429)*
```coq
Definition fold_rel {𝔅 𝔄} (Ke: pctx (uniq_borₛ 𝔅) 𝔄) (y y': ~~𝔄) : Prop :=
  ∃ d g idx, y' = pctx_set Ke y (uniq_bor_set_meta (pctx_get Ke y) d g idx).
```

**`type_vplace_slice_uniq_absorb_instr`** — the absorb of a reborrow of the whole referent of the unique borrow at the position `Kf` of the focused element (`pctx_fields Kf`): `SliceAtLty (pctx_plug Kf (UniqLty (OfTy ty) β)) px (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))` to `SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))`; the body of the borrow of every other element gets the phantom of the reborrow (a blocked whole referent at its current value); the blocking map loses its entries at that position in the other elements; at the whole referent of a unique borrow, `β` alive, `α ⊑ β`, a prophecy-independent referent type; one package per element paid by `skips max_usize` *(typing/slice_uniq_absorb.v:362)*
```coq
Lemma type_vplace_slice_uniq_absorb_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
    α β px :
  let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
  let lt' := pctx_plug Kf (UniqLty (UniqBlocked ty α) β) in
  pctx_fields Kf →
  syn_pindep 𝔇 = true →
  lty_colok false lt = true →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L β →
  lctx_lft_incl E L α β →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (skips max_usize (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path (pctx_app Kf (PUniq β PHole)) [])
      (pctx_vpath K) (Some (px_len px 0)) a.2)]).
```

**`unblock_tctx_vplace_slice_ucol`** — when `α` ends, the column `SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))` (`pctx_fields Kf`; made by `type_vplace_slice_uniq_absorb_instr`) is unblocked at once to `SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))`: the referent of the borrow of every element at the denotation of the refinement of its blocked leaf (the final value of the reborrow at the real lender, the current value at the phantoms), the element `y` becoming `elem_set_ucur Kf y z`; at the whole referent of a unique borrow, `β` alive; the borrows of all the elements are opened at once (one later credit for all), the new values observed through a share of all the referents at a fresh lifetime *(typing/slice_uniq_unblock.v:400)*
```coq
Lemma unblock_tctx_vplace_slice_ucol {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α
    β
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_fields Kf →
  pctx_hnsl K →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  lctx_lft_alive E L β →
  unblock_tctx E L α T T' f →
  unblock_tctx E L α
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs, length zs = length (pctx_get K x.1) ∧
        x'.1 = pctx_set K x.1 (zip_with (elem_set_ucur Kf) (pctx_get K x.1) zs) ∧
        ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
          vπ z π = place_rfn_den (blk_rfn (uniq_bor_current (pctx_get Kf y)) x.2
            (false :: pctx_path Kf (fcode j ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`type_vplace_slice_uniq_absorb_own_instr`** — the absorb of `type_vplace_slice_uniq_absorb_instr` in `Owned` mode at the end of the allocation (`pctx_ltail K = true`: the slice in a box, e.g. `&mut Box<[(&mut T, U)]>`); one package per element paid by `skips max_usize` (the later credit of each rebody and the laters of the mode) *(typing/slice_uniq_absorb.v:473)*
```coq
Lemma type_vplace_slice_uniq_absorb_own_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
    α β px :
  let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
  let lt' := pctx_plug Kf (UniqLty (UniqBlocked ty α) β) in
  pctx_fields Kf →
  syn_pindep 𝔇 = true →
  lty_colok false lt = true →
  pctx_hnsl K →
  pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L β →
  lctx_lft_incl E L α β →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (skips max_usize (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path (pctx_app Kf (PUniq β PHole)) [])
      (pctx_vpath K) (Some (px_len px 0)) a.2)]).
```

**`unblock_tctx_vplace_slice_ucol_own`** — the column unblock of `unblock_tctx_vplace_slice_ucol` in `Owned` mode at the whole pointee of a box (also the tail of a struct there or a split part: `pctx_box_tail K = true`); the laters of the mode stripped at once; the byte tree unchanged (the bytes of the borrows are their pointers) *(typing/slice_uniq_unblock.v:592)*
```coq
Lemma unblock_tctx_vplace_slice_ucol_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α
    β
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_fields Kf →
  pctx_hnsl K →
  pctx_box_tail K = true →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  lctx_lft_alive E L β →
  unblock_tctx E L α T T' f →
  unblock_tctx E L α
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (UniqBlocked ty α) β))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs, length zs = length (pctx_get K x.1) ∧
        x'.1 = pctx_set K x.1 (zip_with (elem_set_ucur Kf) (pctx_get K x.1) zs) ∧
        ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
          vπ z π = place_rfn_den (blk_rfn (uniq_bor_current (pctx_get Kf y)) x.2
            (false :: pctx_path Kf (fcode j ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`type_vplace_slice_uniq_share_absorb_instr`** — the share-absorb through the unique borrow at the position `Kf` of the focused element (`pctx_fields Kf`), whose whole referent is shared at `α`: `SliceAtLty (pctx_plug Kf (UniqLty (OfTy ty) β)) px (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))` to `SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))`; the referent of the borrow of every other element is shared at `α` too (at its current value; the value of the place does not change); at the whole referent of a unique borrow, `α` alive, `α ⊑ β`, `ty` outlives `α`; one package per element paid by `skips max_usize` *(typing/slice_uniq_share.v:234)*
```coq
Lemma type_vplace_slice_uniq_share_absorb_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
    α β px :
  let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
  let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
  pctx_fields Kf →
  lty_colok false lt = true →
  is_Some (pctx_uend K) →
  elctx_sat E L (ty_outlives_E ty α) →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L α →
  lctx_lft_incl E L α β →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (skips max_usize (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[a]).
```

**`unblock_tctx_vplace_slice_ushr`** — when `α` ends, the column `SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))` (`pctx_fields Kf`; made by `type_vplace_slice_uniq_share_absorb_instr`) is unblocked at once to `SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))` at the same value: the referent of every element's borrow given back by the inheritance of its share; at the whole referent of a unique borrow, `pctx_lft K` and `β` alive *(typing/slice_uniq_share.v:579)*
```coq
Lemma unblock_tctx_vplace_slice_ushr {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α
    β
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_fields Kf →
  pctx_hnsl K →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L β →
  unblock_tctx E L α T T' f →
  unblock_tctx E L α
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
```

**`type_vplace_slice_uniq_share_absorb_own_instr`** — the share-absorb of `type_vplace_slice_uniq_share_absorb_instr` in `Owned` mode at the end of the allocation (`pctx_ltail K = true`: the slice in a box, e.g. `&mut Box<[(&mut T, U)]>`); one package per element paid by `skips max_usize` (the later credits of each share and the laters of the mode) *(typing/slice_uniq_share.v:333)*
```coq
Lemma type_vplace_slice_uniq_share_absorb_own_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇)
    α β px :
  let lt := pctx_plug Kf (UniqLty (OfTy ty) β) in
  let lt' := pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β) in
  pctx_fields Kf →
  lty_colok false lt = true →
  pctx_hnsl K →
  pctx_ltail K = true →
  elctx_sat E L (ty_outlives_E ty α) →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L α →
  lctx_lft_incl E L α β →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (skips max_usize (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[a]).
```

**`unblock_tctx_vplace_slice_ushr_own`** — the column unblock of `unblock_tctx_vplace_slice_ushr` in `Owned` mode at the whole pointee of a box (also the tail of a struct there or a split part: `pctx_box_tail K = true`), at the same value; the laters of the mode stripped at once *(typing/slice_uniq_share.v:676)*
```coq
Lemma unblock_tctx_vplace_slice_ushr_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kf: pctx (uniq_borₛ 𝔇) 𝔄) (ty: type 𝔇) α
    β
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_fields Kf →
  pctx_hnsl K →
  pctx_box_tail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L β →
  unblock_tctx E L α T T' f →
  unblock_tctx E L α
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (ShrBlocked (OfTy ty) α) β))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Kf (UniqLty (OfTy ty) β))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
```

**`elem_set_ucur`** — the value of an element whose unique borrow at `Kf` has the referent `x` *(typing/slice_uniq_unblock.v:278)*
```coq
Definition elem_set_ucur {𝔅 𝔄} (Kf: pctx (uniq_borₛ 𝔅) 𝔄) (y: ~~𝔄) (x: ~~𝔅) : ~~𝔄 :=
  pctx_set Kf y (uniq_bor_set_current (pctx_get Kf y) x).
```

**`type_vplace_asslice_unfold_struct_at_instr`** — the same at the slice place of an array at any hole; also `type_vplace_asslice_fold_struct_at_instr` (back) *(typing/slice_elem_place.v:495)*
```coq
Lemma type_vplace_asslice_unfold_struct_at_instr {𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} E L I p n
    `{!ArrayLen n} Lay (Ke: pctx (structₛ Lay 𝔄l) 𝔅) (ty: type 𝔅) (K: pctx (arrayₛ n 𝔅) 𝔄)
    `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (struct_ty Lay tyl)))) = [] →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (AsSliceLty n ty (SliceLty (pctx_plug Ke (OfTy (struct_ty Lay tyl)))))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (AsSliceLty n ty
      (SliceLty (pctx_plug Ke (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)))))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_slice_focus_path_instr`** — the element `k` of a uniform slice place of elements `lte` (`lty_colok`, without blocked leaves and receipts) focused at a path `p ◁ᵥ usize` (consumed; precondition: `k < len`): `SliceLty lte` to `SliceAtLty lte (VariableLength p) lte`, whose element `k` is the hole of `PSliceAt` (the place `PEIndex`, whose program checks `k` against the length read from the metadata of the slice), at a slice-typed hole where the program has that metadata (`wp_meta (pctx_pos K) = true`, also a premise of the other focus rules) of any context that is not a part of a slice place (`pctx_hnsl K`; below a shared reference a change of the view; in `Uniq` mode at the whole referent of a unique borrow), at the hole of concatenation steps (`pctx_concats Ks`); also `type_vplace_slice_focus_const_instr` (at a constant index `k`) *(typing/slice_focus_place.v:164)*
```coq
Lemma type_vplace_slice_focus_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
  let lt := pctx_plug Ks (SliceLty lte) in
  let lt' := pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte) in
  lty_colok false lte = true →
  pat_blk_lfts (lty_pat lte) = [] →
  (∀ e mm, lty_ncol lte e mm = 0) →
  pctx_hnsl K →
  pctx_concats Ks →
  wp_meta (pctx_pos K) = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a; i], λ mask π,
      Z.to_nat i < length (pctx_get Ks (pctx_get K a.1)) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
```

**`type_vplace_slice_unfocus_instr`** — … and back (unconditional) *(typing/slice_focus_place.v:293)*
```coq
Lemma type_vplace_slice_unfocus_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) px :
  let lt := pctx_plug Ks (SliceAtLty lte px lte) in
  let lt' := pctx_plug Ks (SliceLty lte) in
  lty_colok false lte = true →
  pat_blk_lfts (lty_pat lte) = [] →
  pctx_hnsl K →
  pctx_concats Ks →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a], post -[a]).
```

**`pctx_cpos`** — the column positions inside an element of a uniform slice place: reached by the fields of structs without an unsized tail and the pointees of boxes of sized types *(typing/slice_absorb_place.v:33)*
```coq
Fixpoint pctx_cpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | GPField _ u _ K _ => negb u && pctx_cpos K
  | @GPOwn _ _ _ 𝔄' b _ K => negb b && syn_sized 𝔄' && pctx_cpos K
  | _ => false
  end.
```

**`type_vplace_slice_absorb_instr`** — the focused element `k`, whose position `Ke` (`pctx_cpos Ke`: below struct fields and boxes) has been borrowed, absorbed: `SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty κ))` to `SliceLty (pctx_plug Ke (UniqBlocked ty κ))`, the other elements' leaves at `Ke` blocked from which nothing was lent (refined by their current values, `syn_pindep`), the blocking map without its entries at their paths (`blk_col_filter`); at a slice-typed hole below no shared reference (`PctxNoShr K`), in `Uniq` mode at the whole referent of a unique borrow *(typing/slice_absorb_place.v:381)*
```coq
Lemma type_vplace_slice_absorb_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
  let lt := pctx_plug Ke (OfTy ty) in
  let lt' := pctx_plug Ke (UniqBlocked ty κ) in
  pctx_cpos Ke →
  syn_pindep 𝔇 = true →
  lty_colok false lt = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post
      -[(a.1, blk_col_filter (pctx_path Ke []) (pctx_vpath K) (Some (px_len px 0)) a.2)]).
```

**`type_vplace_slice_ofty_sumany_at_instr`** — the enums at a position `Ke` of every element (`pctx_fields Ke`) lifted at once to enums at any variant: `SliceLty (pctx_plug Ke (OfTy (enum_ty EL tyl)))` to `SliceLty (pctx_plug Ke (SumAnyLty EL (hmap OfTy tyl)))`, value unchanged, below no shared reference (an enum at any variant is not well formed in a view); also `tctx_oplace_slice_ofty_sumany_at` (in `Owned` mode) *(typing/slice_enum_place.v:329)*
```coq
Lemma type_vplace_slice_ofty_sumany_at_instr {𝔇l 𝔅 𝔄} `{!TCForall Sized 𝔇l} `{!Sized 𝔅} E L I p EL
    (Ke: pctx (enumₛ EL 𝔇l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
    (tyl: typel 𝔇l) :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (enum_ty EL tyl)))) = [] →
  pctx_hnsl K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (enum_ty EL tyl))))]
    (Seq Skip Skip)
    (const
      +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_slice_sumany_fold_at_instr`** — the enums at any variant at `Ke` of every element, whose components are the leaves of the variants, folded back to the leaves of the enums, value unchanged, at any slice-typed hole; also `tctx_oplace_slice_sumany_fold_at` (in `Owned` mode) *(typing/slice_enum_place.v:355)*
```coq
Lemma type_vplace_slice_sumany_fold_at_instr {𝔇l 𝔅 𝔄} `{!Sized 𝔅} E L I p EL
    (Ke: pctx (enumₛ EL 𝔇l) 𝔅)
    (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔇l) :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl)))) = [] →
  pctx_hnsl K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL (hmap (λ _ ty, OfTy ty) tyl))))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (enum_ty EL tyl))))])
    (λ post '-[x], post -[x]).
```

**`type_vplace_slice_absorb_sumany_instr`** — the absorb at a component of an enum at any variant: the focused element `k`, whose position `Kc` (`pctx_cpos`) in the payload of variant `j` of the enum at `Ke` (`pctx_cpos`) has been borrowed, absorbed: `SliceAtLty (pctx_plug Ke (SumAnyLty EL lts)) px (pctx_plug Ke (SumAnyLty EL lts'))` to `SliceLty (pctx_plug Ke (SumAnyLty EL lts'))` with `lts +!! j = pctx_plug Kc (OfTy ty)` and `lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))`; the other elements at variant `j` get a blocked leaf from which nothing was lent (`syn_pindep`), those at another variant are unchanged, the blocking map loses its entries at the paths of the column (`pctx_path Kc (false :: pctx_path Ke [])`: the payloads of all variants are below `false`); at most one variant with blocked leaves (`lty_colok` of the result); otherwise as `type_vplace_slice_absorb_instr` *(typing/slice_enum_place.v:667)*
```coq
Lemma type_vplace_slice_absorb_sumany_instr {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
    (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ px :
  let lt := pctx_plug Ke (SumAnyLty EL lts) in
  let lt' := pctx_plug Ke (SumAnyLty EL lts') in
  pctx_cpos Ke →
  pctx_cpos Kc →
  syn_pindep 𝔇 = true →
  lts +!! j = pctx_plug Kc (OfTy ty) →
  lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)) →
  (∀ i, i ≠ j → pat_blk_lfts (lty_pat (lts +!! i)) = []) →
  lty_colok false lt' = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Kc (false :: pctx_path Ke []))
      (pctx_vpath K) (Some (px_len px 0)) a.2)]).
```

**`type_vplace_slice_union_unfold_at_instr`** — the unions at `Ke` (`pctx_fields Ke`) of every element of a uniform slice place unfolded into the unions of the leaves of their fields valid in `vm` (`uapart`), with the obligation that every element has the valid fields `vm` (each element's node allocates its own counting storage) *(typing/slice_union_col.v:257)*
```coq
Lemma type_vplace_slice_union_unfold_at_instr {UL 𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L I p
    (Ke: pctx (unionₛ UL 𝔄l) 𝔅) (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoRes K} `{!PctxVRoot K}
    (tyl: typel 𝔄l) (vm: list bool) :
  uapart UL 𝔄l vm →
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (union_ty UL tyl)))) = [] →
  pctx_hnsl K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (union_ty UL tyl))))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UnionLty UL tyl (uleaves tyl vm))))])
    (λ post '-[x], λ mask π, Forall (λ y, upat_p (pctx_get Ke y).2 = vm) (pctx_get K x.1)
      ∧ post -[x] mask π).
```

**`type_vplace_slice_union_fold_at_instr`** — the unions of leaves at `Ke` of every element folded back (at any hole; the valid fields of each element are those of its node) *(typing/slice_union_col.v:543)*
```coq
Lemma type_vplace_slice_union_fold_at_instr {UL 𝔄l 𝔅 𝔄} E L I p (Ke: pctx (unionₛ UL 𝔄l) 𝔅)
    (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l)
    (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
  pctx_fields Ke →
  pat_blk_lfts (lty_pat (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os))))) = [] →
  pctx_hnsl K →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UnionLty UL tyl (uofty os))))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy (union_ty UL (uftys tyl os)))))])
    (λ post '-[x], post -[x]).
```

**`pctx_ucpos`** — the positions inside an element reached by the fields of structs without an unsized tail and the fields of unfolded unions *(typing/slice_union_absorb.v:25)*
```coq
Fixpoint pctx_ucpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | GPField _ u _ K _ => negb u && pctx_ucpos K
  | PUnionF _ _ _ _ _ K => pctx_ucpos K
  | _ => false
  end.
```

**`type_vplace_slice_absorb_union_instr`** — the absorb through union fields at the whole referent of a unique borrow, or in `Owned` mode along the tail path of the root (`pctx_ltail K`, e.g. the pointee of `Box<[T]>`): the focused element `k`, whose position `Ke` (`pctx_ucpos Ke`, `PctxUExcl Ke`) has been borrowed, absorbed; each other element's unions give up the bytes of the leaf at `Ke` to its blocked leaf *(typing/slice_union_absorb.v:282)*
```coq
Lemma type_vplace_slice_absorb_union_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄)
    `{!PctxUExcl Ke} (ty: type 𝔇) κ px :
  let lt := pctx_plug Ke (OfTy ty) in
  let lt' := pctx_plug Ke (UniqBlocked ty κ) in
  pctx_ucpos Ke →
  syn_pindep 𝔇 = true →
  lty_colok false lt' = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post
      -[(a.1, blk_col_filter (pctx_path Ke []) (pctx_vpath K) (Some (px_len px 0)) a.2)]).
```

**`unblock_tctx_vplace_slice_col_union`** — the column unblock through union fields at the whole referent of a unique borrow: after `κ`, the column `Ke` (`pctx_ucpos Ke`, `PctxUExcl Ke`) of every element is given back as in `unblock_tctx_vplace_slice_col_cpos`; the bytes of each leaf return to the counting storage of its unions and are written into the bytes of those unions in the value (`pctx_wset`) *(typing/slice_union_unblock.v:368)*
```coq
Lemma unblock_tctx_vplace_slice_col_union {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke}
    (ty: type 𝔇) κ
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_ucpos Ke →
  pctx_hnsl K →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs: list (~~𝔇 * list fbyte), length zs = length (pctx_get K x.1) ∧
        x'.1 = pctx_set K x.1 (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get K x.1) zs) ∧
        ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
          vπ z.1 π = place_rfn_den
            (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`unblock_tctx_vplace_slice_col_union_own`** — the column unblock through union fields in `Owned` mode (`pctx_box_tail K`: the pointee of `Box<[T]>`, its unsized tail, or a split part there): as `unblock_tctx_vplace_slice_col_union`, and the bytes recorded for the slice in the box get the final bytes of the column (`vplace_col_finb`) *(typing/slice_union_unblock_own.v:324)*
```coq
Lemma unblock_tctx_vplace_slice_col_union_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) `{!PctxUExcl Ke}
    (ty: type 𝔇) κ
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_ucpos Ke →
  pctx_hnsl K →
  pctx_box_tail K = true →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs: list (~~𝔇 * list fbyte), length zs = length (pctx_get K x.1) ∧
        x'.1 = pctx_set K (pctx_bset K x.1 0 (vplace_col_finb K Ke x π))
          (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get K x.1) zs) ∧
        ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
          vπ z.1 π = place_rfn_den
            (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`type_vplace_slice_freeze_sumany_instr`** — the column freeze at a component of an enum at any variant: `SliceLty (pctx_plug Ke (SumAnyLty EL lts))` to `SliceLty (pctx_plug Ke (SumAnyLty EL lts'))` with `lts +!! j = pctx_plug Kc (OfTy ty)` and `lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))`: every element at variant `j` gets a blocked leaf at `κ` from which nothing was lent at `Kc`, those at another variant are unchanged, the blocking map loses its entries at the paths of the column (`blk_col_filter (pctx_path Kc (false :: pctx_path Ke [])) … None`); the premises of `type_vplace_slice_absorb_sumany_instr` without the focus and those of `type_vplace_slice_freeze_instr` *(typing/slice_enum_place.v:927)*
```coq
Lemma type_vplace_slice_freeze_sumany_instr {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
    (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ :
  let lt := pctx_plug Ke (SumAnyLty EL lts) in
  let lt' := pctx_plug Ke (SumAnyLty EL lts') in
  pctx_cpos Ke →
  pctx_cpos Kc →
  syn_pindep 𝔇 = true →
  lts +!! j = pctx_plug Kc (OfTy ty) →
  lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)) →
  (∀ i, i ≠ j → pat_blk_lfts (lty_pat (lts +!! i)) = []) →
  lty_colok false lt' = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_incl E L κ (pctx_blft K) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty lt)]
    (skips (S (pctx_vne K)) (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Kc (false :: pctx_path Ke []))
      (pctx_vpath K) None a.2)]).
```

**`unblock_tctx_vplace_slice_col_sumany`** — the column unblock through an enum at any variant, at the whole referent of a unique borrow: after `κ`, `SliceLty (pctx_plug Ke (SumAnyLty EL lts'))` to `SliceLty (pctx_plug Ke (SumAnyLty EL lts))` with `lts +!! j = pctx_plug Kc (OfTy ty)` and `lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ))` (`pctx_cpos Ke`, `pctx_cpos Kc`): every element at variant `j` gets the leaf at `Kc` of its payload back at the denotation of the refinement of its blocked leaf, with some bytes written into the records of the boxes above it (`sumany_col_wset`); the elements at another variant are unchanged *(typing/slice_enum_unblock.v:587)*
```coq
Lemma unblock_tctx_vplace_slice_col_sumany {𝔄 𝔅 𝔇 𝔅l 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
    (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_cpos Ke →
  pctx_cpos Kc →
  lts +!! j = pctx_plug Kc (OfTy ty) →
  lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)) →
  pctx_hnsl K →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL lts'))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL lts))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs: list (option (~~𝔇 * list fbyte)), length zs = length (pctx_get K x.1) ∧
        x'.1 = pctx_set K x.1
          (zip_with (sumany_col_wset EL Ke (sumany_tyl lts) j Kc) (pctx_get K x.1) zs) ∧
        ∀ i y a, pctx_get K x.1 !! i = Some y → psum_proj j (pctx_get Ke y) = Some a →
          ∃ z, zs !! i = Some (Some z) ∧
            vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Kc a) x.2
              (pctx_path Kc (false :: pctx_path Ke (fcode i ++ pctx_vpath K)))) π) ∧
      f π xl xl').
```

**`sumany_col_wset`** — the value of an element after the column unblock through an enum at any variant: at variant `j` (and `z = Some z'`), `pctx_wset` through the payload (`pctx_app Ke (PSum EL tyl j a Kc)`) at the value `z'.1` and the bytes `z'.2`; otherwise unchanged *(typing/slice_enum_unblock.v:27)*
```coq
Definition sumany_col_wset {𝔄 𝔇 𝔅l} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄) (tyl: typel 𝔅l)
    (j: fin (length 𝔅l)) (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (y: ~~𝔄) (z: option (~~𝔇 * list fbyte)) : ~~𝔄 :=
  match z, psum_proj j (pctx_get Ke y) with
  | Some z', Some a => pctx_wset (pctx_app Ke (PSum EL tyl j a Kc)) y z'.1 z'.2
  | _, _ => y
  end.
```

**`unblock_tctx_vplace_slice_col_sumany_own`** — the same column unblock through an enum at any variant in `Owned` mode (`pctx_box_tail K`: the pointee of `Box<[T]>`, its unsized tail, or a split part there), at a position reached by the fields of structs (`pctx_fields Ke`, `pctx_fields Kc`): as `unblock_tctx_vplace_slice_col_sumany`, and the bytes recorded for the slice in the box get the final bytes of the payloads at variant `j` (`vplace_sumany_col_finb`) *(typing/slice_enum_unblock_own.v:476)*
```coq
Lemma unblock_tctx_vplace_slice_col_sumany_own {𝔄 𝔅 𝔇 𝔅l 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
    (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_fields Ke →
  pctx_fields Kc →
  lts +!! j = pctx_plug Kc (OfTy ty) →
  lts' = hlist_set lts j (pctx_plug Kc (UniqBlocked ty κ)) →
  pctx_hnsl K →
  pctx_box_tail K = true →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL lts'))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (SumAnyLty EL lts))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs: list (option (~~𝔇 * list fbyte)), length zs = length (pctx_get K x.1) ∧
        x'.1 = pctx_set K
          (pctx_bset K x.1 0 (vplace_sumany_col_finb K EL Ke (sumany_tyl lts) j Kc x π))
          (zip_with (sumany_col_wset EL Ke (sumany_tyl lts) j Kc) (pctx_get K x.1) zs) ∧
        ∀ i y a, pctx_get K x.1 !! i = Some y → psum_proj j (pctx_get Ke y) = Some a →
          ∃ z, zs !! i = Some (Some z) ∧
            vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Kc a) x.2
              (pctx_path Kc (false :: pctx_path Ke (fcode i ++ pctx_vpath K)))) π) ∧
      f π xl xl').
```

**`type_vplace_slice_share_absorb_sumany_instr`** — the share-absorb at a component of an enum at any variant: the focused element, whose position `Kc` (`pctx_cpos`) in the payload of variant `j` of the enum at `Ke` (`pctx_cpos`) is shared at `κ`, absorbed: `SliceAtLty (pctx_plug Ke (SumAnyLty EL lts)) px (pctx_plug Ke (SumAnyLty EL lts'))` to `SliceLty (pctx_plug Ke (SumAnyLty EL lts'))` with `lts +!! j = pctx_plug Kc (OfTy ty)` and `lts' = hlist_set lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ))`; the leaves at `Kc` of the other elements at variant `j` are shared at `κ` too, those at another variant are unchanged; the value, the refinement and the blocking map do not change; otherwise as `type_vplace_slice_share_absorb_instr` (a `Copy` leaf type) *(typing/slice_enum_share.v:419)*
```coq
Lemma type_vplace_slice_share_absorb_sumany_instr {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
    (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) `{!Copy ty} κ px :
  let lt := pctx_plug Ke (SumAnyLty EL lts) in
  let lt' := pctx_plug Ke (SumAnyLty EL lts') in
  pctx_cpos Ke →
  pctx_cpos Kc →
  lts +!! j = pctx_plug Kc (OfTy ty) →
  lts' = hlist_set lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ)) →
  lty_colok false lt = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  elctx_sat E L (ty_outlives_E ty κ) →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[a]).
```

**`type_vplace_slice_share_absorb_sumany_gen_instr`** — the share-absorb at a component of an enum at any variant for a leaf of any type (as `type_vplace_slice_share_absorb_gen_instr`) *(typing/slice_enum_share.v:434)*
```coq
Lemma type_vplace_slice_share_absorb_sumany_gen_instr {𝔄 𝔅 𝔇 𝔅l} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
    (lts lts': hlist lty 𝔅l) j (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (ty: type 𝔇) κ px :
  let lt := pctx_plug Ke (SumAnyLty EL lts) in
  let lt' := pctx_plug Ke (SumAnyLty EL lts') in
  pctx_cpos Ke →
  pctx_cpos Kc →
  lts +!! j = pctx_plug Kc (OfTy ty) →
  lts' = hlist_set lts j (pctx_plug Kc (ShrBlocked (OfTy ty) κ)) →
  lty_colok false lt = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  elctx_sat E L (ty_outlives_E ty κ) →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (skips max_usize (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[a]).
```

**`type_vplace_slice_freeze_instr`** — the column freeze: `SliceLty (pctx_plug Ke (OfTy ty))` to `SliceLty (pctx_plug Ke (UniqBlocked ty κ))` (`pctx_cpos Ke`: struct fields and pointees of boxes; `syn_pindep`), every element's leaf at `Ke` blocked at `κ` from which nothing was lent, the blocking map without its entries at the column (`blk_col_filter … None`); `κ` included in the lifetimes of the enclosing borrows (`pctx_blft K`), as for a borrow; the batch of receipts of the new column minted by `S (pctx_vne K)` more `Skip`s; below no shared reference, at a slice-typed hole at the whole referent of a unique borrow or at the tail of its allocation. Paths that blocked different columns so reach one place type *(typing/slice_absorb_place.v:741)*
```coq
Lemma type_vplace_slice_freeze_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ :
  let lt := pctx_plug Ke (OfTy ty) in
  let lt' := pctx_plug Ke (UniqBlocked ty κ) in
  pctx_cpos Ke →
  syn_pindep 𝔇 = true →
  lty_colok false lt = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_incl E L κ (pctx_blft K) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceLty lt)]
    (skips (S (pctx_vne K)) (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (pctx_vpath K) None a.2)]).
```

**`type_vplace_asslice_absorb_instr`** — the absorb at the slice place `AsSliceLty n aty _` of an array (the referent of `&mut [T; n]`, the pointee of `Box<[T; n]>`: `is_Some (pctx_uend K) ∨ pctx_ltail K = true`): as `type_vplace_slice_absorb_instr`, the paths of the column below `fcode 0` of the array; also `type_vplace_asslice_focus_blk_path_instr`, `type_vplace_asslice_focus_blk_const_instr`, `type_vplace_asslice_unfocus_blk_instr` (the focus and unfocus there with blocked columns, the receipts of the focused copy minted by the `Skip`s) *(typing/slice_absorb_place.v:850)*
```coq
Lemma type_vplace_asslice_absorb_instr {𝔄 𝔅 𝔇} `{!Sized 𝔇} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
    (ty: type 𝔇) κ px :
  let lt := pctx_plug Ke (OfTy ty) in
  let lt' := pctx_plug Ke (UniqBlocked ty κ) in
  pctx_cpos Ke →
  syn_pindep 𝔇 = true →
  lty_colok false lt = true →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceAtLty lt px lt'))]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty lt'))])
    (λ post '-[a], post -[(a.1, blk_col_filter (pctx_path Ke []) (fcode 0 ++ pctx_vpath K)
      (Some (px_len px 0)) a.2)]).
```

**`type_vplace_slice_absorb_dep_instr`** — the absorb for a leaf type `ty` of any kind (e.g. a unique borrow): the other elements' leaves at the column position `Ke` (`pctx_cpos`: struct fields and pointees of boxes) blocked from which nothing was lent, each refined by a fresh variable `ξs !!! j` (the entries `col_entries` of the blocking map), resolved to the current value of the leaf (the observation in the transformer; the leaves are shared at a fresh lifetime for the tokens of their dependencies) and reserved by the borrow; below no shared reference, in `Uniq` mode at the whole referent of a unique borrow (`is_Some (pctx_uend K)`) *(typing/slice_absorb_dep_box.v:429)*
```coq
Lemma type_vplace_slice_absorb_dep_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
  let lt := pctx_plug Ke (OfTy ty) in
  let lt' := pctx_plug Ke (UniqBlocked ty κ) in
  pctx_cpos Ke →
  lty_colok false lt = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], λ mask π, ∀ ξs, length ξs = length (pctx_get K a.1) →
      (∀ j y, j ≠ px_len px 0 → pctx_get K a.1 !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π) →
      post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ a.2)] mask π).
```

**`type_vplace_slice_absorb_dep_own_instr`** — the same absorb in `Owned` mode (the pointee of a box, `pctx_ltail K = true`, also below a unique borrow): at the column position `Ke` (`pctx_cpos`); the leaves become prophetic (the byte tree of the slice place changes at them to their byte prophecies where they are in the region of the slice, and does not change below a box), the fresh variables are reserved by the enclosing unique borrows; the share of the leaves needs `ty_lft ty` alive *(typing/slice_absorb_dep_box.v:853)*
```coq
Lemma type_vplace_slice_absorb_dep_own_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
  let lt := pctx_plug Ke (OfTy ty) in
  let lt' := pctx_plug Ke (UniqBlocked ty κ) in
  pctx_cpos Ke →
  lty_colok false lt = true →
  pctx_hnsl K →
  pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L (ty_lft ty) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], λ mask π, ∀ ξs, length ξs = length (pctx_get K a.1) →
      (∀ j y, j ≠ px_len px 0 → pctx_get K a.1 !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π) →
      post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ a.2)] mask π).
```

**`type_vplace_slice_share_absorb_instr`** — the share-absorb: the focused element `k`, whose position `Ke` (`pctx_cpos Ke`: below struct fields and boxes) has been shared at `κ`, absorbed: `SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (ShrBlocked (OfTy ty) κ))` to `SliceLty (pctx_plug Ke (ShrBlocked (OfTy ty) κ))`, the leaf at `Ke` of every other element shared at `κ` too (value, refinement and blocking map unchanged); for a `Copy` leaf type included in `κ`, `κ` alive; below no shared reference, at a slice-typed hole at the whole referent of a unique borrow or at the tail of its allocation *(typing/slice_share_place.v:554)*
```coq
Lemma type_vplace_slice_share_absorb_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) `{!Copy ty}
    κ px :
  let lt := pctx_plug Ke (OfTy ty) in
  let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) κ) in
  pctx_cpos Ke →
  lty_colok false lt = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  elctx_sat E L (ty_outlives_E ty κ) →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[a]).
```

**`type_vplace_slice_share_absorb_gen_instr`** — the share-absorb of a leaf of any type (as `type_vplace_slice_share_absorb_instr` without `Copy`): the leaf of each other element shared with the credits of one package, minted by `skips max_usize` (a slice has at most `max_usize` elements) *(typing/slice_share_place.v:569)*
```coq
Lemma type_vplace_slice_share_absorb_gen_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
  let lt := pctx_plug Ke (OfTy ty) in
  let lt' := pctx_plug Ke (ShrBlocked (OfTy ty) κ) in
  pctx_cpos Ke →
  lty_colok false lt = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  elctx_sat E L (ty_outlives_E ty κ) →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')]
    (skips max_usize (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
    (λ post '-[a], post -[a]).
```

**`type_vplace_slice_focus_blk_path_instr`** — the focus on an element of a uniform slice place whose elements have blocked leaves or receipts (columns blocked by `type_vplace_slice_absorb_instr`): as `type_vplace_slice_focus_path_instr` with `lty_colok` as the only condition on the elements, the receipts of the focused copy minted by `lty_num_receipts lte` more `Skip`s (`skips`), below no shared reference (`PctxNoShr K`), at a slice-typed hole at the whole referent of a unique borrow or at the tail of its allocation; also `type_vplace_slice_focus_blk_const_instr` (at a constant index) *(typing/slice_absorb_place.v:482)*
```coq
Lemma type_vplace_slice_focus_blk_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
  let lt := pctx_plug Ks (SliceLty lte) in
  let lt' := pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte) in
  lty_colok false lte = true →
  pctx_hnsl K →
  pctx_concats Ks →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  wp_meta (pctx_pos K) = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
    (skips (lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a; i], λ mask π,
      Z.to_nat i < length (pctx_get Ks (pctx_get K a.1)) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
```

**`type_vplace_slice_unfocus_blk_instr`** — … and back *(typing/slice_absorb_place.v:580)*
```coq
Lemma type_vplace_slice_unfocus_blk_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) px :
  let lt := pctx_plug Ks (SliceAtLty lte px lte) in
  let lt' := pctx_plug Ks (SliceLty lte) in
  lty_colok false lte = true →
  pctx_hnsl K →
  pctx_concats Ks →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a], post -[a]).
```

**`unblock_tctx_vplace_slice_col`** — when `κ` ends, the blocked column `Ke` (`pctx_fields Ke`) of a uniform slice place, `SliceLty (pctx_plug Ke (UniqBlocked ty κ))`, is unblocked at once to `SliceLty (pctx_plug Ke (OfTy ty))`: every element at the denotation of the refinement of its blocked leaf (`place_rfn_den` of `blk_rfn`: the final value of a real lender, the current value or the value of the variable of a phantom), for a leaf type of any kind (the equalizers become observations through a share of the leaves at a fresh lifetime); at the whole referent of a unique borrow (`is_Some (pctx_uend K)`), below no shared reference *(typing/slice_unblock_place.v:398)*
```coq
Lemma unblock_tctx_vplace_slice_col {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_fields Ke →
  pctx_hnsl K →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ xs, length xs = length (pctx_get K x.1) ∧
        x'.1 = pctx_set K x.1 (zip_with (pctx_set Ke) (pctx_get K x.1) xs) ∧
        ∀ j y z, pctx_get K x.1 !! j = Some y → xs !! j = Some z →
          vπ z π = place_rfn_den
            (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`unblock_tctx_vplace_slice_col_own`** — the same column unblock at the whole pointee of a box, at the unsized tail of a struct there or at a part of a split slice place there (`pctx_box_tail K = true`, below any steps, also below a unique borrow), in `Owned` mode: the bytes recorded for the slice in the box get the final bytes of the column (`vplace_col_finb`), the masks of the real lenders' leaves shrink *(typing/slice_unblock_own.v:814)*
```coq
Lemma unblock_tctx_vplace_slice_col_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_fields Ke →
  pctx_hnsl K →
  pctx_box_tail K = true →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ xs, length xs = length (pctx_get K x.1) ∧
        x'.1 = pctx_set K (pctx_bset K x.1 0 (vplace_col_finb K Ke x π))
          (zip_with (pctx_set Ke) (pctx_get K x.1) xs) ∧
        ∀ j y z, pctx_get K x.1 !! j = Some y → xs !! j = Some z →
          vπ z π = place_rfn_den
            (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`unblock_tctx_vplace_slice_col_tail`** — the same column unblock at a slice reached from the whole referent of a unique borrow (`is_Some (pctx_uend K)`) by the tail fields of structs (`pctx_fat Kt true = true`; e.g. the unsized tail of `struct S { a: u64, t: [T] }` behind `&mut S`): the slice is in `Owned` mode there, below no box; the new value of the tail is written at `Kt` in the referent *(typing/slice_unblock_own.v:1150)*
```coq
Lemma unblock_tctx_vplace_slice_col_tail {𝔄 𝔉 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
    (K: pctx 𝔉 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kt: pctx (sliceₛ 𝔄) 𝔉) (Ke: pctx 𝔇 𝔄)
    (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_fields Ke →
  pctx_fat Kt true = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (pctx_plug Kt (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
    (p ◁ₗ pctx_plug K (pctx_plug Kt (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ xs, length xs = length (pctx_get Kt (pctx_get K x.1)) ∧
        x'.1 = pctx_set K x.1 (pctx_set Kt (pctx_get K x.1)
          (zip_with (pctx_set Ke) (pctx_get Kt (pctx_get K x.1)) xs)) ∧
        ∀ j y z, pctx_get Kt (pctx_get K x.1) !! j = Some y → xs !! j = Some z →
          vπ z π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
            (pctx_path Ke (fcode j ++ pctx_path Kt (pctx_vpath K)))) π) ∧
      f π xl xl').
```

**`unblock_tctx_vplace_slice_col_cpos`** — the column unblock at the whole referent of a unique borrow at a column position below boxes (`pctx_cpos Ke`: fields of structs and pointees of boxes of sized types, e.g. `*a[i].0` for `a: &mut [(Box<u64>, u64)]`): every element `y` becomes `pctx_wset Ke y z.1 z.2`, its leaf at the denotation of the refinement of its blocked leaf and the bytes `z.2` written into the records of the boxes above the leaf *(typing/slice_unblock_box.v:442)*
```coq
Lemma unblock_tctx_vplace_slice_col_cpos {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_cpos Ke →
  pctx_hnsl K →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs: list (~~𝔇 * list fbyte), length zs = length (pctx_get K x.1) ∧
        x'.1 = pctx_set K x.1 (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get K x.1) zs) ∧
        ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
          vπ z.1 π = place_rfn_den
            (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`unblock_tctx_vplace_slice_col_cpos_own`** — the same column unblock through boxes in `Owned` mode (`pctx_ltail K = true`, e.g. `*b[i].0` for `b: Box<[(Box<u64>, u64)]>` or `b: &mut Box<[(Box<u64>, u64)]>`), at a column position below a box (`pctx_in_region Ke = false`): the bytes of the slice do not change, every element `y` becomes `pctx_wset Ke y z.1 z.2` *(typing/slice_unblock_box.v:737)*
```coq
Lemma unblock_tctx_vplace_slice_col_cpos_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ
    (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_cpos Ke →
  pctx_in_region Ke = false →
  pctx_hnsl K →
  pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (UniqBlocked ty κ))) +:: T)
    (p ◁ₗ pctx_plug K (SliceLty (pctx_plug Ke (OfTy ty))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs: list (~~𝔇 * list fbyte), length zs = length (pctx_get K x.1) ∧
        x'.1 = pctx_set K x.1 (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get K x.1) zs) ∧
        ∀ j y z, pctx_get K x.1 !! j = Some y → zs !! j = Some z →
          vπ z.1 π = place_rfn_den
            (blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`unblock_tctx_vplace_slice_col_tail_cpos`** — the column unblock through boxes (`pctx_cpos Ke`) at the unsized tail of the referent of a unique borrow (`pctx_fat Kt true`; e.g. `*b.data[i].0` for `b: &mut T`, `struct T { len: usize, data: [(Box<u64>, u64)] }`), as `unblock_tctx_vplace_slice_col_tail`, every element `y` becoming `pctx_wset Ke y z.1 z.2` *(typing/slice_box_arr.v:313)*
```coq
Lemma unblock_tctx_vplace_slice_col_tail_cpos {𝔄 𝔉 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p
    (K: pctx 𝔉 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Kt: pctx (sliceₛ 𝔄) 𝔉) (Ke: pctx 𝔇 𝔄)
    (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_cpos Ke →
  pctx_fat Kt true = true →
  pctx_hnsl K →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (pctx_plug Kt (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
    (p ◁ₗ pctx_plug K (pctx_plug Kt (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs: list (~~𝔇 * list fbyte), length zs = length (pctx_get Kt (pctx_get K x.1)) ∧
        x'.1 = pctx_set K x.1 (pctx_set Kt (pctx_get K x.1)
          (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (pctx_get Kt (pctx_get K x.1)) zs)) ∧
        ∀ j y z, pctx_get Kt (pctx_get K x.1) !! j = Some y → zs !! j = Some z →
          vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
            (pctx_path Ke (fcode j ++ pctx_path Kt (pctx_vpath K)))) π) ∧
      f π xl xl').
```

**`unblock_tctx_vplace_asslice_col`** — the same column unblock at the slice place `AsSliceLty n aty _` of an array that is the whole referent of a unique borrow (`&mut [T; n]`, `is_Some (pctx_uend K)`): the new value of the array is `parray_set n` of the unblocked elements, the element paths are below `fcode 0` of the array *(typing/slice_unblock_place.v:533)*
```coq
Lemma unblock_tctx_vplace_asslice_col {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
    (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_fields Ke →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
    (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ xs, length xs = n ∧
        x'.1 = pctx_set K x.1 (parray_set n (pctx_get K x.1)
          (zip_with (pctx_set Ke) (array_to_list (pctx_get K x.1)) xs)) ∧
        ∀ j y z, array_to_list (pctx_get K x.1) !! j = Some y → xs !! j = Some z →
          vπ z π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
            (pctx_path Ke (fcode j ++ fcode 0 ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`unblock_tctx_vplace_asslice_col_cpos`** — the column unblock through boxes (`pctx_cpos Ke`) at the slice place of an array that is the whole referent of a unique borrow (`*a[i].0` for `a: &mut [(Box<u64>, u64); n]`): the new value of the array is `parray_set n` of the elements `pctx_wset Ke y z.1 z.2`, the element paths below `fcode 0` of the array *(typing/slice_box_arr.v:140)*
```coq
Lemma unblock_tctx_vplace_asslice_col_cpos {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
    (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_cpos Ke →
  is_Some (pctx_uend K) →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
    (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs: list (~~𝔇 * list fbyte), length zs = n ∧
        x'.1 = pctx_set K x.1 (parray_set n (pctx_get K x.1)
          (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (array_to_list (pctx_get K x.1)) zs)) ∧
        ∀ j y z, array_to_list (pctx_get K x.1) !! j = Some y → zs !! j = Some z →
          vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
            (pctx_path Ke (fcode j ++ fcode 0 ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`unblock_tctx_vplace_asslice_col_cpos_own`** — the column unblock through boxes (`pctx_cpos Ke`, `pctx_in_region Ke = false`) at the slice place of an array along the tail path of the root in `Owned` mode (`pctx_ltail K`, e.g. `Box<[(Box<u64>, u64); n]>` below a unique borrow): after `κ` every element gets the leaf at `Ke` back, at the denotation of the refinement of its blocked leaf; the bytes of the elements do not change *(typing/slice_box_arr_own.v:26)*
```coq
Lemma unblock_tctx_vplace_asslice_col_cpos_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p n
    `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
    (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_cpos Ke →
  pctx_in_region Ke = false →
  pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
    (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ zs: list (~~𝔇 * list fbyte), length zs = n ∧
        x'.1 = pctx_set K x.1 (parray_set n (pctx_get K x.1)
          (zip_with (λ y z, pctx_wset Ke y z.1 z.2) (array_to_list (pctx_get K x.1)) zs)) ∧
        ∀ j y z, array_to_list (pctx_get K x.1) !! j = Some y → zs !! j = Some z →
          vπ z.1 π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
            (pctx_path Ke (fcode j ++ fcode 0 ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`unblock_tctx_vplace_asslice_col_own`** — the column unblock of `unblock_tctx_vplace_asslice_col` in `Owned` mode, at the slice place of an array that is the whole pointee of a box (also the tail of a struct there: `pctx_box_tail K = true`; e.g. `&mut Box<[T; n]>`); the bytes recorded for the array in the box get the final bytes of the blocked leaves (`vplace_acol_finb`) *(typing/slice_unblock_arr_own.v:52)*
```coq
Lemma unblock_tctx_vplace_asslice_col_own {𝔄 𝔅 𝔇 𝔄l 𝔄l'} `{!Sized 𝔄} `{!Sized 𝔇} p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (aty: type 𝔄) (Ke: pctx 𝔇 𝔄)
    (ty: type 𝔇) κ (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
  pctx_fields Ke →
  pctx_hnsl K →
  pctx_box_tail K = true →
  lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) →
  unblock_tctx E L κ T T' f →
  unblock_tctx E L κ
    (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (UniqBlocked ty κ)))) +:: T)
    (p ◁ₗ pctx_plug K (AsSliceLty n aty (SliceLty (pctx_plug Ke (OfTy ty)))) +:: T')
    (λ π '(x -:: xl), λ '(x' -:: xl'), x'.2 = x.2 ∧
      (∃ xs, length xs = n ∧
        x'.1 = pctx_set K (pctx_bset K x.1 0 (vplace_acol_finb K Ke x π))
          (parray_set n (pctx_get K x.1)
          (zip_with (pctx_set Ke) (array_to_list (pctx_get K x.1)) xs)) ∧
        ∀ j y z, array_to_list (pctx_get K x.1) !! j = Some y → xs !! j = Some z →
          vπ z π = place_rfn_den (blk_rfn (pctx_get Ke y) x.2
            (pctx_path Ke (fcode j ++ fcode 0 ++ pctx_vpath K))) π) ∧
      f π xl xl').
```

**`type_vplace_slice_split_blk_path_instr`** — the split of a uniform slice place whose elements may have blocked leaves or receipts, at the hole of concatenation steps `Ks` (`pctx_concats Ks`), at a run-time index: the second part holds the receipts of the columns again, minted by `lty_ncol lte` more `Skip`s (`skips`), and the blocking map is re-keyed to the paths of the elements in the parts (`blk_split_rel` at the path `pctx_path Ks (pctx_vpath K)` of the sub-slice); below no shared reference (`PctxNoShr K`), at a slice-typed hole at the whole referent of a unique borrow or at the tail of its allocation; also `type_vplace_slice_split_blk_const_instr` (at a constant index), `type_vplace_slice_split_blk_end_instr` (at `EndLength k`, at a position with the metadata) *(typing/slice_split_place.v:515)*
```coq
Lemma type_vplace_slice_split_blk_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
  let lt := pctx_plug Ks (SliceLty lte) in
  let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
  lty_colok false lte = true →
  pctx_hnsl K →
  pctx_concats Ks →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
    (skips (lty_ncol lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a; i], λ mask π,
      Z.to_nat i ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i →
        ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) (Z.to_nat i) a.2 ζm'
          → post -[(a.1, ζm')] mask π)).
```

**`type_vplace_slice_join_blk_path_instr`** — … and the join, the blocking map re-keyed back (`blk_split_rel` of the new map and the old one); also `type_vplace_slice_join_blk_const_instr`, `type_vplace_slice_join_blk_end_instr` (at `EndLength k`) *(typing/slice_split_place.v:725)*
```coq
Lemma type_vplace_slice_join_blk_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
  let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
  let lt' := pctx_plug Ks (SliceLty lte) in
  pctx_hnsl K →
  pctx_concats Ks →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'; pi ◁ᵥ int_ty usize])
    (λ post '-[a], λ mask π, ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K))
      (px_len (VariableLength pi) 0) ζm' a.2 →
      post -[(a.1, ζm'); Z.of_nat (px_len (VariableLength pi) 0)] mask π).
```

**`type_vplace_slice_subslice_to_array_blk_instr`** — a sub-slice of known length `k` of such a slice place as the array place `ArrayLty k lte` of its elements (precondition: the length is `k`): the array holds the receipts of each element, minted by `k * lty_num_receipts lte` more `Skip`s; the blocking map does not change (the elements are at the same paths); also `type_vplace_slice_array_to_subslice_blk_instr` (back, for `0 < k`, minting the `lty_ncol lte` receipts of the columns) *(typing/slice_split_place.v:915)*
```coq
Lemma type_vplace_slice_subslice_to_array_blk_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
    (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
  let lt := pctx_plug Ks (SliceLty lte) in
  let lt' := pctx_plug Ks (ArrayLty k lte) in
  lty_colok false lte = true →
  pctx_hnsl K →
  pctx_concats Ks →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt]
    (skips (k * lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
```

**`type_vplace_asslice_split_blk_path_instr`** — the same split at the slice place `AsSliceLty n aty _` of an array (the referent of `&mut [T; n]`, the pointee of `Box<[T; n]>`: `is_Some (pctx_uend K) ∨ pctx_ltail K = true`), the blocking map re-keyed at the path `pctx_path Ks (fcode 0 ++ pctx_vpath K)` of the sub-slice; also `type_vplace_asslice_split_blk_const_instr`, the joins `type_vplace_asslice_join_blk_path_instr`, `type_vplace_asslice_join_blk_const_instr`, and the array conversions `type_vplace_asslice_subslice_to_array_blk_instr`, `type_vplace_asslice_array_to_subslice_blk_instr` (an `EndLength` split is a constant split there: the length of the array is static) *(typing/slice_split_place.v:1084)*
```coq
Lemma type_vplace_asslice_split_blk_path_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) pi :
  let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
  let lt' := AsSliceLty n aty
    (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi))) in
  lty_colok false lte = true →
  pctx_concats Ks →
  is_Some (pctx_uend K) ∨ pctx_ltail K = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
    (skips (lty_ncol lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a; i], λ mask π,
      Z.to_nat i ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i →
        ∀ ζm', blk_split_rel (pctx_path Ks (fcode 0 ++ pctx_vpath K)) (Z.to_nat i) a.2 ζm' →
          post -[(a.1, ζm')] mask π)).
```

**`type_vplace_asslice_focus_path_instr`** — the same at the slice place of an array at any hole; also `type_vplace_asslice_focus_const_instr`, `type_vplace_asslice_unfocus_instr` *(typing/slice_focus_place.v:364)*
```coq
Lemma type_vplace_asslice_focus_path_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
    (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoRes K} `{!PctxVRoot K}
    (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (ty: type 𝔄) (lte: lty 𝔄) pi :
  let lt := AsSliceLty n ty (pctx_plug Ks (SliceLty lte)) in
  let lt' := AsSliceLty n ty (pctx_plug Ks (SliceAtLty lte (VariableLength pi) lte)) in
  lty_colok false lte = true →
  pat_blk_lfts (lty_pat lte) = [] →
  (∀ e mm, lty_ncol lte e mm = 0) →
  pctx_concats Ks →
  wp_meta (pctx_pos K) = true →
  lctx_lft_alive E L (pctx_lft K) →
  typed_instr E L I
    +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
    (Seq Skip Skip)
    (const +[p ◁ₗ pctx_plug K lt'])
    (λ post '-[a; i], λ mask π,
      Z.to_nat i < length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
      (px_len (VariableLength pi) 0 = Z.to_nat i → post -[a] mask π)).
```

### Case analysis on enums

**`type_case_vplace_deep`** — match on an enum place (`p ◁ₗ pctx_plug K _`, `PctxNoShr K`): owned (`K = POwn n K'`, the liveness premise `static` on an owned path) or behind `&uniq`/boxes *(typing/place_deep.v:173)*
```coq
Lemma type_case_vplace_deep {EL 𝔄l 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} `{!TCForall Sized 𝔄l} (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' →
  lctx_lft_alive E L (pctx_lft K) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗ pctx_plug K (SumLty EL tyl i (OfTy (tyl +!! i))) +:: T) (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C
    (p ◁ₗ pctx_plug K (OfTy (enum_ty EL tyl)) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr K p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K x.1) in
      (trl -!! i) post (x -:: cl))%type.
```

**`type_case_vplace_sumany_deep`** — the same for an enum at any variant, owned or behind `&uniq`/boxes (`p ◁ₗ pctx_plug K _`, `PctxNoShr K`): strictly inside the referent of the innermost unique borrow, or that whole referent (the discriminant read while the body of the borrow is open); no `Skip`; the lifetimes to access the path alive (`pctx_lft`) *(typing/place_sum_any_deep.v:439)*
```coq
Lemma type_case_vplace_sumany_deep {EL 𝔄l 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (lts: hlist lty 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' →
  sumany_discr EL lts →
  lctx_lft_alive E L (pctx_lft K) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗ pctx_plug K (SumLty EL (sumany_tyl lts) i (lts +!! i)) +:: T) (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C
    (p ◁ₗ pctx_plug K (SumAnyLty EL lts) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr K p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K x.1) in
      (trl -!! i) post (x -:: cl))%type.
```

**`type_case_vplace_sum_deep`** — the case on the discriminant of a sum place at a known variant `i` (the code after a join whose signatures fix the variant), owned or behind `&uniq`/boxes (`p ◁ₗ pctx_plug K _`, `PctxNoShr K`): only branch `i` is typed, at the same context; the discriminant is read from the rest of the bytes of the variant, or with the payload if it owns its bytes (`discr_rest` or `lty_forget`) *(typing/place_sum_any_deep.v:612)*
```coq
Lemma type_case_vplace_sum_deep {EL 𝔄l 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (i: fin (length 𝔄l)) (lt: lty (𝔄l !!ₗ i))
    (T: tctx 𝔅l) el el' tr :
  IntoPlistc el el' →
  discr_rest EL 𝔄l i ∨ lty_forget lt →
  lctx_lft_alive E L (pctx_lft K) →
  typed_body E L I C (p ◁ₗ pctx_plug K (SumLty EL tyl i lt) +:: T) (el' -!! i) tr -∗
  typed_body E L I C
    (p ◁ₗ pctx_plug K (SumLty EL tyl i lt) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr K p)) of el)
    tr.
```

**`discr_rest`** — no read of the discriminator overlaps the payload of variant `j` (tagged layouts, `discr_rest_tagged`) *(typing/place_sum_any.v:755)*
```coq
Definition discr_rest (EL: enum_layout) (𝔄l: syn_typel) (j: fin (length 𝔄l)) : Prop :=
  ∀ offset it, (offset, it) ∈ discr_reads (enum_discr EL 𝔄l) →
    (offset + int_size it ≤ enum_offset EL 𝔄l j ∨ enum_offset EL 𝔄l j + syn_bsize (𝔄l !!ₗ j) ≤ offset)%nat.
```

**`sumany_discr`** — the discriminant of an enum at any variant can be read: at each variant, `discr_rest` or the payload owns its bytes (`lty_forget`: moved-out leaves in the payload of an enum keep the bytes of the moved value; a blocked leaf owns none) *(typing/place_sum_any.v:764)*
```coq
Definition sumany_discr `{!typeG Σ} (EL: enum_layout) {𝔄l} (lts: hlist lty 𝔄l) : Prop :=
  ∀ j, discr_rest EL 𝔄l j ∨ lty_forget (lts +!! j).
```

**`discr_rest_tagged`** — tagged layouts read the tag only *(typing/place_sum_any.v:771)*
```coq
Lemma discr_rest_tagged (𝔄l: syn_typel) (j: fin (length 𝔄l)) :
  discr_rest (tagged_layout (syn_mty <$> 𝔄l)) 𝔄l j.
```

**`type_case_vplace_pshr`** — match on an enum place behind `&shr` *(typing/place_pshr.v:2043)*
```coq
Lemma type_case_vplace_pshr {EL 𝔄l 𝔅 𝔄 𝔅l 𝔇} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L I (C: cctx 𝔇) p
    (K: pctx (at_thin_ptrₛ 𝔅) 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} κ (K2: pctx (enumₛ EL 𝔄l) 𝔅) (tyl: typel 𝔄l)
    (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_alive E L (pctx_lft' K2 κ) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 (SumLty EL tyl i (OfTy (tyl +!! i)))) κ) +:: T)
    (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C
    (p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 (OfTy (enum_ty EL tyl))) κ) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (pctx_app K (PShr κ K2)) p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K2 (pctx_get K x.1).2) in
      (trl -!! i) post (x -:: cl))%type.
```

**`type_case_vplace_res_view`** — match on an enum place in the view of the referent of a resolved `&mut` at the root (`PResUniq κ K2`; also below shared references and at the whole referent of a nested `&mut` in the view): branch `i` at the sum place at variant `i`, the discriminant read through the guards of the view (views own nothing); also below unfolded unions in the view (the hole closed at the same bytes) *(typing/place_res_case.v:791)*
```coq
Lemma type_case_vplace_res_view {EL 𝔄l 𝔅 𝔅l 𝔇} `{!TCForall Sized 𝔄l} E L I (C: cctx 𝔇) p κ
    (K2: pctx (enumₛ EL 𝔄l) 𝔅)
    (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' →
  lctx_lft_alive E L (pctx_lft (PResUniq κ K2)) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗ pctx_plug (PResUniq κ K2) (SumLty EL tyl i (OfTy (tyl +!! i))) +:: T)
    (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C
    (p ◁ₗ pctx_plug (PResUniq κ K2) (OfTy (enum_ty EL tyl)) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PResUniq κ K2) p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get (PResUniq κ K2) x.1) in
      (trl -!! i) post (x -:: cl))%type.
```

**`type_case_vplace_res_view_sumany`** — the same for an enum at any variant in the view (below no shared reference): the discriminant read from the rest of the bytes of the variant, and from the guards of the bytes of the view of the payload where a read of the discriminator overlaps it (`sumany_discr`: niche layouts with payloads that own their bytes) *(typing/place_res_case.v:816)*
```coq
Lemma type_case_vplace_res_view_sumany {EL 𝔄l 𝔅 𝔅l 𝔇} E L I (C: cctx 𝔇) p κ
    (K2: pctx (enumₛ EL 𝔄l) 𝔅) `{!PctxNoShr K2} (lts: hlist lty 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' →
  sumany_discr EL lts →
  lctx_lft_alive E L (pctx_lft (PResUniq κ K2)) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗ pctx_plug (PResUniq κ K2) (SumLty EL (sumany_tyl lts) i (lts +!! i)) +:: T)
    (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C
    (p ◁ₗ pctx_plug (PResUniq κ K2) (SumAnyLty EL lts) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PResUniq κ K2) p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get (PResUniq κ K2) x.1) in
      (trl -!! i) post (x -:: cl))%type.
```

**`type_case_oplace_res_view`** — `type_case_vplace_res_view` at an owned root: the resolved `&mut` at the hole of an owned path `K1` (`p ◁ₗown{n} K1[ResUniqLty (K2[_]) κ]`); the pointer of the borrow is loaded first *(typing/place_res_case.v:838)*
```coq
Lemma type_case_oplace_res_view {EL 𝔄l 𝔅 𝔄 𝔅l 𝔇} `{!TCForall Sized 𝔄l} E L I (C: cctx 𝔇) p n
    (K1: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxOwnedPath K1} κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
    (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' →
  lctx_lft_alive E L (pctx_lft (PLocal n (pctx_app K1 (PResUniq κ K2)))) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 (SumLty EL tyl i (OfTy (tyl +!! i)))) κ) +::
      T)
    (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C
    (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 (OfTy (enum_ty EL tyl))) κ) +:: T)
    (case:
      (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PLocal n (pctx_app K1 (PResUniq κ K2))) p))
      of el)
    (λ post '(x -:: cl),
      let 'xinj i _ := to_xsum (pctx_get (PLocal n (pctx_app K1 (PResUniq κ K2))) x.1) in
      (trl -!! i) post (x -:: cl))%type.
```

**`type_case_oplace_res_view_sumany`** — `type_case_vplace_res_view_sumany` at an owned root *(typing/place_res_case.v:863)*
```coq
Lemma type_case_oplace_res_view_sumany {EL 𝔄l 𝔅 𝔄 𝔅l 𝔇} E L I (C: cctx 𝔇) p n
    (K1: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxOwnedPath K1} κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
    `{!PctxNoShr K2} (lts: hlist lty 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' →
  sumany_discr EL lts →
  lctx_lft_alive E L (pctx_lft (PLocal n (pctx_app K1 (PResUniq κ K2)))) →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗown{n} pctx_plug K1
      (ResUniqLty (pctx_plug K2 (SumLty EL (sumany_tyl lts) i (lts +!! i))) κ)
      +:: T) (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C
    (p ◁ₗown{n} pctx_plug K1 (ResUniqLty (pctx_plug K2 (SumAnyLty EL lts)) κ) +:: T)
    (case:
      (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PLocal n (pctx_app K1 (PResUniq κ K2))) p))
      of el)
    (λ post '(x -:: cl),
      let 'xinj i _ := to_xsum (pctx_get (PLocal n (pctx_app K1 (PResUniq κ K2))) x.1) in
      (trl -!! i) post (x -:: cl))%type.
```

### Resolved unique borrows

**`type_oplace_res_uniq_to_shr_instr`** — a resolved `&uniq` can be read as `&shr` *(typing/place_res.v:200)*
```coq
Lemma type_oplace_res_uniq_to_shr_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p n (K: pctx (uniq_borₛ 𝔅) 𝔄)
    `{!PctxOwnedPath K} κ (ty: type 𝔅) :
  pctx_no_sum K →
  lctx_lft_alive E L κ →
  typed_instr E L I
    +[p ◁ₗown{n} pctx_plug K (OfRes (&uniq{κ} ty))]
    (place_resolve.skipn 1)
    (const +[p ◁ₗown{n} pctx_plug (pctx_retype K (at_thin_ptrₛ 𝔅)) (ShrLty (OfTy ty) κ)])
    (λ post '-[x], post -[((x.1.1, pctx_reset K x.1.2
      ((uniq_bor_thin_ptr (pctx_get K x.1.2), uniq_bor_current (pctx_get K x.1.2))
        : ~~ (at_thin_ptrₛ 𝔅))), x.2)]).
```

**`type_case_oplace_res`** — match through a resolved place *(typing/place_res.v:305)*
```coq
Lemma type_case_oplace_res {EL 𝔄l 𝔄 𝔅l 𝔇} `{!Sized 𝔄, !TCForall Sized 𝔄l} E L I (C: cctx 𝔇) p n
    (K: pctx (enumₛ EL 𝔄l) 𝔄)
    `{!PctxOwnedPath K} (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
  IntoPlistc el el' →
  ([∗ nat] i < length 𝔄l, typed_body E L I C
    (p ◁ₗown{n} pctx_plug K (SumLty EL tyl i (OfRes (tyl +!! i))) +:: T) (el' -!! i) (trl -!! i)) -∗
  typed_body E L I C
    (p ◁ₗown{n} pctx_plug K (OfRes (enum_ty EL tyl)) +:: T)
    (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_expr K p)) of el)
    (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K x.1.2) in
      (trl -!! i) post (x -:: cl))%type.
```

**`type_drop_oplace_res_instr`** — drop a resolved place *(typing/place_res_ops.v:5255)*
```coq
Lemma type_drop_oplace_res_instr {𝔄} E L I p n (nz: Z) {az: Z} (lt: lty 𝔄) :
  lty_freeb lt = true →
  n = lty_size lt →
  nz = Z.of_nat n →
  az = Z.of_nat (lty_align lt) →
  typed_instr E L I
    +[p ◁ₗown{n} lt]
    (drop_boxes lt p #☠;; new_delete.delete [ #nz; #az; p])%E
    (λ _, +[])
    (λ post '-[x], post -[]).
```

### Projection rules

The place rules at the place reached by a projection sequence `pjs` (fields, derefs, runtime and constant indices) from the leaf `OfTy T` at the hole of `K` (for the read, also from a shared-blocked leaf or a leaf below a shared reference, `proj_rd`) (`design_docs/deep-projection-rules.md`). All are derived from the rules above. The elaboration `proj_ctx` (and its mode-aware form `proj_unf`, which also gives the number `k` of packages of the ghost unfolding and folding back, paid by leading `Skip`s) gives the context `K'` of the projected place in `T`, its type, and its value `g`, update `s` and bounds `o` in list normal form, as functions of the values `ks` of the runtime indices (the index elements `idx_tctx (proj_paths pjs)`). Derivations: `solve_proj_rd` (the read), `solve_proj_unf`, `solve_proj_ctx`.

**`proj`** — a projection: a field, a dereference, a runtime index (a path `pi ◁ᵥ int_ty usize`), a constant index, the sub-array of the elements `[from, to)` of an array (`[from, n - to)` at `from_end`; MIR's `Subslice`), elaborated to the part of `sub_len n from to fe` elements of the slice place of the array, seen as an array (`AsArrayLty`, `Kss`) *(typing/place_proj_base.v:96)*
```coq
Inductive proj := PjField (i: nat) | PjDeref | PjIndex (pi: path) | PjConstIndex (k: nat)
  | PjSubslice (from to: nat) (from_end: bool).
```

**`idx_tctx`** — the index elements of a projection sequence *(typing/place_proj_base.v:142)*
```coq
Fixpoint idx_tctx (pis: list path) : tctx (replicate (length pis) (intₛ usize)) :=
  match pis with
  | [] => +[]
  | pi :: pis => pi ◁ᵥ int_ty usize +:: idx_tctx pis
  end.
```

**`proj_idx_ok`** — the index paths have the values `ks` *(typing/place_proj_base.v:136)*
```coq
Definition proj_idx_ok (pis: list path) (ks: list nat) : Prop :=
  Forall2 (λ pi k, px_len (VariableLength pi) 0 = k) pis ks.
```

**`proj_ctx`** — the elaboration of a projection sequence against a type *(typing/place_proj_base.v:274)*
```coq
Inductive proj_ctx : list proj → ∀ {𝔄}, type 𝔄 → ∀ {𝔅}, pctx 𝔅 𝔄 → type 𝔅 →
    (list nat → ~~𝔄 → ~~𝔅) → (list nat → ~~𝔄 → ~~𝔅 → ~~𝔄) → (list nat → ~~𝔄 → Prop) → Prop :=
| pj_nil {𝔄} (ty: type 𝔄) :
    proj_ctx [] ty PHole ty (λ _ x, x) (λ _ _ y, y) (λ _ _, True)
(* A field of a struct, or of a struct with an unsized tail ([u = true]; its last field is
   the tail). The fields are sized but the unsized tail. *)
| pj_field {𝔄lb 𝔄 𝔄la 𝔅} L (u: bool) (tyb: typel 𝔄lb) (ty: type 𝔄) (tya: typel 𝔄la) pjs
    (K: pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K tyh g s o →
    Forall Sized (if u then removelast (𝔄lb ++ 𝔄 :: 𝔄la) else 𝔄lb ++ 𝔄 :: 𝔄la) →
    let Kf := GPField L u (hmap (λ _, OfTy) tyb) PHole (hmap (λ _, OfTy) tya) in
    proj_ctx (PjField (length 𝔄lb) :: pjs) (gstruct_ty L u (tyb h++ ty +:: tya))
      (GPField L u (hmap (λ _, OfTy) tyb) K (hmap (λ _, OfTy) tya)) tyh
      (λ ks x, g ks (pctx_get Kf x)) (λ ks x y, pctx_set Kf x (s ks (pctx_get Kf x) y))
      (λ ks x, o ks (pctx_get Kf x))
| pj_own {𝔄 𝔅} `{!Sized 𝔄} n (ty: type 𝔄) pjs (K: pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K tyh g s o →
    proj_ctx (PjDeref :: pjs) (own_ty n ty) (POwn n K) tyh
      (λ ks x, g ks x.2) (λ ks x y, (x.1, s ks x.2 y)) (λ ks x, o ks x.2)
| pj_uniq {𝔄 𝔅} κ (ty: type 𝔄) pjs (K: pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K tyh g s o →
    proj_ctx (PjDeref :: pjs) (&uniq{κ} ty)%T (PUniq κ K) tyh
      (λ ks x, g ks (uniq_bor_current x))
      (λ ks x y, uniq_bor_set_current x (s ks (uniq_bor_current x) y))
      (λ ks x, o ks (uniq_bor_current x))
| pj_shr {𝔄 𝔅} κ (ty: type 𝔄) pjs (K: pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K tyh g s o →
    proj_ctx (PjDeref :: pjs) (&shr{κ} ty)%T (PShr κ K) tyh
      (λ ks x, g ks x.2) (λ ks x y, (x.1, s ks x.2 y)) (λ ks x, o ks x.2)
| pj_index_array {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} n `{!ArrayLen n} (ty: type 𝔄) pi pjs (K: pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K tyh g s o →
    proj_ctx (PjIndex pi :: pjs) (array_ty n ty)
      (PAsSlice n ty (Kidx ty (VariableLength pi) inhabitant K)) tyh
      (λ ks x, g (tail ks) (array_to_list x !!! hd 0 ks))
      (λ ks x y, parray_set n x
        (<[hd 0 ks := s (tail ks) (array_to_list x !!! hd 0 ks) y]> (array_to_list x)))
      (λ ks x, hd 0 ks < n ∧ o (tail ks) (array_to_list x !!! hd 0 ks))
| pj_index_slice {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} (ty: type 𝔄) pi pjs (K: pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K tyh g s o →
    proj_ctx (PjIndex pi :: pjs) (slice_ty ty)
      (Kidx ty (VariableLength pi) inhabitant K) tyh
      (λ ks xs, g (tail ks) (xs !!! hd 0 ks))
      (λ ks xs y, <[hd 0 ks := s (tail ks) (xs !!! hd 0 ks) y]> xs)
      (λ ks xs, hd 0 ks < length xs ∧ o (tail ks) (xs !!! hd 0 ks))
| pj_cindex_array {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} n `{!ArrayLen n} (ty: type 𝔄) k pjs (K: pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K tyh g s o →
    proj_ctx (PjConstIndex k :: pjs) (array_ty n ty)
      (PAsSlice n ty (Kidx ty (ConstLength k) inhabitant K)) tyh
      (λ ks x, g ks (array_to_list x !!! k))
      (λ ks x y, parray_set n x (<[k := s ks (array_to_list x !!! k) y]> (array_to_list x)))
      (λ ks x, k < n ∧ o ks (array_to_list x !!! k))
| pj_cindex_slice {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} (ty: type 𝔄) k pjs (K: pctx 𝔅 𝔄) tyh g s o :
    proj_ctx pjs ty K tyh g s o →
    proj_ctx (PjConstIndex k :: pjs) (slice_ty ty) (Kidx ty (ConstLength k) inhabitant K) tyh
      (λ ks xs, g ks (xs !!! k)) (λ ks xs y, <[k := s ks (xs !!! k) y]> xs)
      (λ ks xs, k < length xs ∧ o ks (xs !!! k))
(* The sub-array of the [k = sub_len n from to fe] elements from [from] of an array
   ([Kss]), nonempty (its shared view is made from those of its elements). Its value and
   update are those of [Kss]. *)
| pj_subslice_array {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} n `{!ArrayLen n} (ty: type 𝔄)
    from to fe k `{!ArrayLen k} pjs (K: pctx 𝔅 (arrayₛ k 𝔄)) tyh g s o :
    sub_len n from to fe = k → 0 < k →
    proj_ctx pjs (array_ty k ty) K tyh g s o →
    proj_ctx (PjSubslice from to fe :: pjs) (array_ty n ty)
      (PAsSlice n ty (Ksub ty from k (sub_wit k) K)) tyh
      (λ ks x, g ks (pctx_get (Kss n ty from k) x))
      (λ ks x y, pctx_set (Kss n ty from k) x (s ks (pctx_get (Kss n ty from k) x) y))
      (λ ks x, from + k ≤ n ∧ o ks (pctx_get (Kss n ty from k) x))
(* The rest of a slice after its first [from] elements ([PjSubslice from 0 true]): the right
   part of the split of the slice at [from]. *)
| pj_subslice_slice {𝔄 𝔅} `{!Sized 𝔄} (ty: type 𝔄) from pjs (K: pctx 𝔅 (sliceₛ 𝔄)) tyh g s o :
    proj_ctx pjs (slice_ty ty) K tyh g s o →
    proj_ctx (PjSubslice from 0 true :: pjs) (slice_ty ty)
      (PConcatR (SliceLty (OfTy ty)) K (ConstLength from)) tyh
      (λ ks xs, g ks (drop from xs)) (λ ks xs y, take from xs ++ s ks (drop from xs) y)
      (λ ks xs, from ≤ length xs ∧ o ks (drop from xs))
(* The element [k] from the end of a slice ([PjConstIndex k] elaborated from the end, as
   rustc's [ConstantIndex] with [from_end]): the element after the split at [EndLength k]. *)
| pj_cindex_slice_end {𝔄 𝔅} `{!Sized 𝔄} `{!Inhabited (~~𝔄)} (ty: type 𝔄) k pjs (K: pctx 𝔅 𝔄)
    tyh g s o :
    0 < k →
    proj_ctx pjs ty K tyh g s o →
    proj_ctx (PjConstIndex k :: pjs) (slice_ty ty) (Kidx ty (EndLength k) inhabitant K) tyh
      (λ ks xs, g ks (xs !!! (length xs - k)))
      (λ ks xs y, <[length xs - k := s ks (xs !!! (length xs - k)) y]> xs)
      (λ ks xs, k ≤ length xs ∧ o ks (xs !!! (length xs - k)))
(* A slice without its first [from] and its last [to] elements ([PjSubslice from to true],
   [0 < to]): the left part, before the split at [EndLength to], of the right part of the
   split of the slice at [from]. *)
| pj_subslice_slice_end {𝔄 𝔅} `{!Sized 𝔄} (ty: type 𝔄) from to pjs (K: pctx 𝔅 (sliceₛ 𝔄))
    tyh g s o :
    0 < to →
    proj_ctx pjs (slice_ty ty) K tyh g s o →
    proj_ctx (PjSubslice from to true :: pjs) (slice_ty ty)
      (PConcatR (SliceLty (OfTy ty)) (PConcatL K (SliceLty (OfTy ty)) (EndLength to)) (ConstLength from)) tyh
      (λ ks xs, g ks (take (length xs - from - to) (drop from xs)))
      (λ ks xs y, take from xs ++ s ks (take (length xs - from - to) (drop from xs)) y ++
        drop (length xs - to) xs)
      (λ ks xs, from + to ≤ length xs ∧ o ks (take (length xs - from - to) (drop from xs))).
```

**`proj_ctx_get`** — the value of the projected place in list normal form *(typing/place_proj_base.v:375)*
```coq
Lemma proj_ctx_get {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o :
  proj_ctx pjs T K ty g s o →
  ∀ ks x,
  proj_idx_ok (proj_paths pjs) ks →
  o ks x →
  pctx_get K x = g ks x.
```

**`proj_ctx_set`** — the update in list normal form *(typing/place_proj_base.v:396)*
```coq
Lemma proj_ctx_set {𝔄 𝔅} pjs (T: type 𝔄) (K: pctx 𝔅 𝔄) ty g s o :
  proj_ctx pjs T K ty g s o →
  ∀ ks x y,
  proj_idx_ok (proj_paths pjs) ks →
  o ks x →
  pctx_set K x y = s ks x y.
```

**`proj_unf`** — the mode-aware elaboration: the unfolding step of each projection by the mode of its hole (owned, below a unique borrow, below a shared reference), with the number `k` of packages (`place_ghost.v`) of the ghost unfolding and of the folding back; the tail of a struct with a slice tail at a runtime index at an owned fat position (`pu_tindex_own`) and at the whole referent of a unique borrow at any depth (`pu_tindex_uniq`), and at a constant index likewise (`pu_tcindex_own`, `pu_tcindex_uniq`); a head field of such a struct likewise (`pu_hfield_own`, `pu_hfield_uniq`: the struct indexed by its fields split at the head field, `𝔄lb ++ 𝔄 :: (𝔄la ++ [sliceₛ ℭ])`; item 10) *(typing/place_proj.v:1410)*
```coq
Inductive proj_unf (E: elctx) (L: llctx) : ∀ {𝔄 ℭ}, pctx ℭ 𝔄 → list proj → type ℭ →
    ∀ {𝔅}, pctx 𝔅 ℭ → type 𝔅 →
    (list nat → ~~ℭ → ~~𝔅) → (list nat → ~~ℭ → ~~𝔅 → ~~ℭ) → (list nat → ~~ℭ → Prop) →
    nat → Prop :=
| pu_nil {𝔄 ℭ} (K: pctx ℭ 𝔄) (T: type ℭ) :
    proj_unf E L K [] T PHole T (λ _ x, x) (λ _ _ y, y) (λ _ _, True) 0
| pu_field {𝔄 𝔄lb ℭ 𝔄la 𝔅} `{!TCForall Sized (𝔄lb ++ ℭ :: 𝔄la)} Lay (K: pctx (structₛ Lay (𝔄lb ++ ℭ :: 𝔄la)) 𝔄)
    (tyb: typel 𝔄lb) (ty: type ℭ) (tya: typel 𝔄la) pjs (K': pctx 𝔅 ℭ) tyh g s o c :
    PctxNoShr K →
    lctx_lft_alive E L (pctx_lft K) →
    proj_unf E L (pctx_app K (Kfield Lay tyb tya)) pjs ty K' tyh g s o c →
    proj_unf E L K (PjField (length 𝔄lb) :: pjs) (struct_ty Lay (tyb h++ ty +:: tya))
      (PField Lay (hmap (λ _ ty, OfTy ty) tyb) K' (hmap (λ _ ty, OfTy ty) tya)) tyh
      (λ ks x, g ks (pctx_get (Kfield Lay tyb tya) x))
      (λ ks x y, pctx_set (Kfield Lay tyb tya) x (s ks (pctx_get (Kfield Lay tyb tya) x) y))
      (λ ks x, o ks (pctx_get (Kfield Lay tyb tya) x))
      (2 + c)
| pu_own {𝔄 ℭ 𝔅} `{!Sized ℭ} (K: pctx (boxₛ ℭ) 𝔄) n (ty: type ℭ) pjs (K': pctx 𝔅 ℭ)
    tyh g s o c :
    PctxNoShr K → lctx_lft_alive E L (pctx_lft K) →
    proj_unf E L (pctx_app K (POwn n PHole)) pjs ty K' tyh g s o c →
    proj_unf E L K (PjDeref :: pjs) (own_ty n ty) (POwn n K') tyh
      (λ ks x, g ks x.2) (λ ks x y, (x.1, s ks x.2 y)) (λ ks x, o ks x.2)
      (2 + c)
| pu_uniq {𝔄 ℭ 𝔅} (K: pctx (uniq_borₛ ℭ) 𝔄) κ (ty: type ℭ) pjs (K': pctx 𝔅 ℭ)
    tyh g s o c :
    PctxNoShr K →
    lctx_lft_alive E L (pctx_lft K ⊓ κ) →
    proj_unf E L (pctx_app K (PUniq κ PHole)) pjs ty K' tyh g s o c →
    proj_unf E L K (PjDeref :: pjs) (&uniq{κ} ty)%T (PUniq κ K') tyh
      (λ ks x, g ks (uniq_bor_current x))
      (λ ks x y, uniq_bor_set_current x (s ks (uniq_bor_current x) y))
      (λ ks x, o ks (uniq_bor_current x))
      (2 + c)
| pu_shr {𝔄 ℭ 𝔅} (K: pctx (at_thin_ptrₛ ℭ) 𝔄) κ (ty: type ℭ) pjs (K': pctx 𝔅 ℭ) tyh g s o :
    PctxNoShr K →
    lctx_lft_alive E L (pctx_lft K) →
    proj_ctx pjs ty K' tyh g s o →
    proj_unf E L K (PjDeref :: pjs) (&shr{κ} ty)%T (PShr κ K') tyh
      (λ ks x, g ks x.2) (λ ks x y, (x.1, s ks x.2 y)) (λ ks x, o ks x.2)
      4
| pu_index_uarr {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} n `{!ArrayLen n} (K: pctx (arrayₛ n ℭ) 𝔄)
    (ty: type ℭ) pi pjs (K': pctx 𝔅 ℭ) tyh g s o c :
    PctxNoShr K →
    lctx_lft_alive E L (pctx_lft K) →
    proj_unf E L (pctx_app K (PAsSlice n ty (Kidx ty (VariableLength pi) inhabitant PHole)))
      pjs ty K' tyh g s o c →
    proj_unf E L K (PjIndex pi :: pjs) (array_ty n ty)
      (PAsSlice n ty (Kidx ty (VariableLength pi) inhabitant K')) tyh
      (λ ks x, g (tail ks) (array_to_list x !!! hd 0 ks))
      (λ ks x y, parray_set n x
        (<[hd 0 ks := s (tail ks) (array_to_list x !!! hd 0 ks) y]> (array_to_list x)))
      (λ ks x, hd 0 ks < n ∧ o (tail ks) (array_to_list x !!! hd 0 ks))
      (8 + c)
| pu_cindex_uarr {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} n `{!ArrayLen n} (K: pctx (arrayₛ n ℭ) 𝔄)
    (ty: type ℭ) k pjs (K': pctx 𝔅 ℭ) tyh g s o c :
    PctxNoShr K →
    lctx_lft_alive E L (pctx_lft K) →
    proj_unf E L (pctx_app K (PAsSlice n ty (Kidx ty (ConstLength k) inhabitant PHole)))
      pjs ty K' tyh g s o c →
    proj_unf E L K (PjConstIndex k :: pjs) (array_ty n ty)
      (PAsSlice n ty (Kidx ty (ConstLength k) inhabitant K')) tyh
      (λ ks x, g ks (array_to_list x !!! k))
      (λ ks x y, parray_set n x (<[k := s ks (array_to_list x !!! k) y]> (array_to_list x)))
      (λ ks x, k < n ∧ o ks (array_to_list x !!! k))
      (8 + c)
(* A nonempty sub-array of an array anywhere below no shared reference: [PjSubslice from to
   fe] is the sub-array of the [k = sub_len n from to fe] elements from [from]
   ([proj_subslice_uarr_unfold]). *)
| pu_subslice_uarr {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} n `{!ArrayLen n} (K: pctx (arrayₛ n ℭ) 𝔄)
    (ty: type ℭ) from to fe k `{!ArrayLen k} pjs (K': pctx 𝔅 (arrayₛ k ℭ)) tyh g s o c :
    sub_len n from to fe = k → 0 < k → PctxNoShr K →
    lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L (pctx_lft (pctx_app K (Kss n ty from k))) →
    proj_unf E L (pctx_app K (Kss n ty from k)) pjs (array_ty k ty) K' tyh g s o c →
    proj_unf E L K (PjSubslice from to fe :: pjs) (array_ty n ty) (pctx_app (Kss n ty from k) K') tyh
      (λ ks x, g ks (pctx_get (Kss n ty from k) x))
      (λ ks x y, pctx_set (Kss n ty from k) x (s ks (pctx_get (Kss n ty from k) x) y))
      (λ ks x, from + k ≤ n ∧ o ks (pctx_get (Kss n ty from k) x))
      (10 + c)
| pu_index_uslice {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} (K: pctx (sliceₛ ℭ) 𝔄) κ
    (ty: type ℭ) pi pjs (K': pctx 𝔅 ℭ) tyh g s o c :
    PctxNoShr K → pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    proj_unf E L (pctx_app K (Kidx ty (VariableLength pi) inhabitant PHole))
      pjs ty K' tyh g s o c →
    proj_unf E L K (PjIndex pi :: pjs) (slice_ty ty)
      (Kidx ty (VariableLength pi) inhabitant K') tyh
      (λ ks xs, g (tail ks) (xs !!! hd 0 ks))
      (λ ks xs y, <[hd 0 ks := s (tail ks) (xs !!! hd 0 ks) y]> xs)
      (λ ks xs, hd 0 ks < length xs ∧ o (tail ks) (xs !!! hd 0 ks))
      (8 + c)
| pu_cindex_uslice {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} (K: pctx (sliceₛ ℭ) 𝔄) κ
    (ty: type ℭ) k pjs (K': pctx 𝔅 ℭ) tyh g s o c :
    PctxNoShr K → pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    proj_unf E L (pctx_app K (Kidx ty (ConstLength k) inhabitant PHole))
      pjs ty K' tyh g s o c →
    proj_unf E L K (PjConstIndex k :: pjs) (slice_ty ty)
      (Kidx ty (ConstLength k) inhabitant K') tyh
      (λ ks xs, g ks (xs !!! k)) (λ ks xs y, <[k := s ks (xs !!! k) y]> xs)
      (λ ks xs, k < length xs ∧ o ks (xs !!! k))
      (8 + c)
(* The tail of a struct with a slice tail at an owned fat position, at a runtime index. *)
| pu_tindex_own {𝔄 𝔄l ℭ 𝔅} `{!TCForall Sized 𝔄l} `{!Sized ℭ} `{!Inhabited (~~ℭ)} m SL
    (K0: pctx (tstructₛ SL (𝔄l ++ [sliceₛ ℭ])) 𝔄) (tyl: typel 𝔄l) (ty: type ℭ) pi pjs
    (K': pctx 𝔅 ℭ) tyh g s o c :
    PctxOwnedPath K0 → pctx_fat K0 true = true →
    proj_unf E L (pctx_app (POwn m K0) (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
      (Kidx ty (VariableLength pi) inhabitant PHole) +[])) pjs ty K' tyh g s o c →
    proj_unf E L (POwn m K0) (PjField (length 𝔄l) :: PjIndex pi :: pjs)
      (tstruct_ty SL (tyl h++ +[slice_ty ty]))
      (GPField SL true (hmap (λ _ ty, OfTy ty) tyl) (Kidx ty (VariableLength pi) inhabitant K') +[])
      tyh
      (λ ks x, g (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks))
      (λ ks x y, pctx_set (Ktail SL tyl) x
        (<[hd 0 ks := s (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks) y]> (pctx_get (Ktail SL tyl) x)))
      (λ ks x, hd 0 ks < length (pctx_get (Ktail SL tyl) x) ∧
        o (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks))
      (6 + c)
(* The same at the whole referent of a unique borrow (at any depth). *)
| pu_tindex_uniq {𝔄 𝔄l ℭ 𝔅} `{!TCForall Sized 𝔄l} `{!Sized ℭ} `{!Inhabited (~~ℭ)} SL
    (K: pctx (tstructₛ SL (𝔄l ++ [sliceₛ ℭ])) 𝔄) (tyl: typel 𝔄l) (ty: type ℭ) pi pjs
    (K': pctx 𝔅 ℭ) tyh g s o c :
    PctxNoShr K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    proj_unf E L (pctx_app K (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
      (Kidx ty (VariableLength pi) inhabitant PHole) +[])) pjs ty K' tyh g s o c →
    proj_unf E L K (PjField (length 𝔄l) :: PjIndex pi :: pjs)
      (tstruct_ty SL (tyl h++ +[slice_ty ty]))
      (GPField SL true (hmap (λ _ ty, OfTy ty) tyl) (Kidx ty (VariableLength pi) inhabitant K') +[])
      tyh
      (λ ks x, g (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks))
      (λ ks x y, pctx_set (Ktail SL tyl) x
        (<[hd 0 ks := s (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks) y]> (pctx_get (Ktail SL tyl) x)))
      (λ ks x, hd 0 ks < length (pctx_get (Ktail SL tyl) x) ∧
        o (tail ks) (pctx_get (Ktail SL tyl) x !!! hd 0 ks))
      (10 + c)
(* The tail at an owned fat position, at a constant index. *)
| pu_tcindex_own {𝔄 𝔄l ℭ 𝔅} `{!TCForall Sized 𝔄l} `{!Sized ℭ} `{!Inhabited (~~ℭ)} m SL
    (K0: pctx (tstructₛ SL (𝔄l ++ [sliceₛ ℭ])) 𝔄) (tyl: typel 𝔄l) (ty: type ℭ) k pjs
    (K': pctx 𝔅 ℭ) tyh g s o c :
    PctxOwnedPath K0 → pctx_fat K0 true = true →
    proj_unf E L (pctx_app (POwn m K0) (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
      (Kidx ty (ConstLength k) inhabitant PHole) +[])) pjs ty K' tyh g s o c →
    proj_unf E L (POwn m K0) (PjField (length 𝔄l) :: PjConstIndex k :: pjs)
      (tstruct_ty SL (tyl h++ +[slice_ty ty]))
      (GPField SL true (hmap (λ _ ty, OfTy ty) tyl) (Kidx ty (ConstLength k) inhabitant K') +[])
      tyh
      (λ ks x, g ks (pctx_get (Ktail SL tyl) x !!! k))
      (λ ks x y, pctx_set (Ktail SL tyl) x
        (<[k := s ks (pctx_get (Ktail SL tyl) x !!! k) y]> (pctx_get (Ktail SL tyl) x)))
      (λ ks x, k < length (pctx_get (Ktail SL tyl) x) ∧ o ks (pctx_get (Ktail SL tyl) x !!! k))
      (6 + c)
(* The same at the whole referent of a unique borrow (at any depth). *)
| pu_tcindex_uniq {𝔄 𝔄l ℭ 𝔅} `{!TCForall Sized 𝔄l} `{!Sized ℭ} `{!Inhabited (~~ℭ)} SL
    (K: pctx (tstructₛ SL (𝔄l ++ [sliceₛ ℭ])) 𝔄) (tyl: typel 𝔄l) (ty: type ℭ) k pjs
    (K': pctx 𝔅 ℭ) tyh g s o c :
    PctxNoShr K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    proj_unf E L (pctx_app K (GPField SL true (hmap (λ _ ty, OfTy ty) tyl)
      (Kidx ty (ConstLength k) inhabitant PHole) +[])) pjs ty K' tyh g s o c →
    proj_unf E L K (PjField (length 𝔄l) :: PjConstIndex k :: pjs)
      (tstruct_ty SL (tyl h++ +[slice_ty ty]))
      (GPField SL true (hmap (λ _ ty, OfTy ty) tyl) (Kidx ty (ConstLength k) inhabitant K') +[])
      tyh
      (λ ks x, g ks (pctx_get (Ktail SL tyl) x !!! k))
      (λ ks x y, pctx_set (Ktail SL tyl) x
        (<[k := s ks (pctx_get (Ktail SL tyl) x !!! k) y]> (pctx_get (Ktail SL tyl) x)))
      (λ ks x, k < length (pctx_get (Ktail SL tyl) x) ∧ o ks (pctx_get (Ktail SL tyl) x !!! k))
      (10 + c)
(* A head field of a struct with a slice tail at an owned fat position. *)
| pu_hfield_own {𝔄 𝔄lb 𝔄h 𝔄la ℭ 𝔅} `{!TCForall Sized (𝔄lb ++ 𝔄h :: 𝔄la)} `{!Sized ℭ} m SL
    (K0: pctx (tstructₛ SL (𝔄lb ++ 𝔄h :: (𝔄la ++ [sliceₛ ℭ]))) 𝔄) (tyb: typel 𝔄lb) (ty: type 𝔄h)
    (tya: typel 𝔄la) (te: type ℭ) pjs (K': pctx 𝔅 𝔄h) tyh g s o c :
    PctxOwnedPath K0 → pctx_fat K0 true = true →
    proj_unf E L (pctx_app (POwn m K0) (Khead SL tyb tya te)) pjs ty K' tyh g s o c →
    proj_unf E L (POwn m K0) (PjField (length 𝔄lb) :: pjs)
      (tstruct_ty SL (tyb h++ ty +:: (tya h++ +[slice_ty te])))
      (GPField SL true (hmap (λ _ ty, OfTy ty) tyb) K'
        (hmap (λ _ ty, OfTy ty) tya h++ +[OfTy (slice_ty te)])) tyh
      (λ ks x, g ks (pctx_get (Khead SL tyb tya te) x))
      (λ ks x y, pctx_set (Khead SL tyb tya te) x (s ks (pctx_get (Khead SL tyb tya te) x) y))
      (λ ks x, o ks (pctx_get (Khead SL tyb tya te) x))
      (0 + c)
(* The same at the whole referent of a unique borrow (at any depth). *)
| pu_hfield_uniq {𝔄 𝔄lb 𝔄h 𝔄la ℭ 𝔅} `{!TCForall Sized (𝔄lb ++ 𝔄h :: 𝔄la)} `{!Sized ℭ} SL
    (K: pctx (tstructₛ SL (𝔄lb ++ 𝔄h :: (𝔄la ++ [sliceₛ ℭ]))) 𝔄) (tyb: typel 𝔄lb) (ty: type 𝔄h)
    (tya: typel 𝔄la) (te: type ℭ) pjs (K': pctx 𝔅 𝔄h) tyh g s o c :
    PctxNoShr K → is_Some (pctx_uend K) →
    lctx_lft_alive E L (pctx_lft K) →
    proj_unf E L (pctx_app K (Khead SL tyb tya te)) pjs ty K' tyh g s o c →
    proj_unf E L K (PjField (length 𝔄lb) :: pjs)
      (tstruct_ty SL (tyb h++ ty +:: (tya h++ +[slice_ty te])))
      (GPField SL true (hmap (λ _ ty, OfTy ty) tyb) K'
        (hmap (λ _ ty, OfTy ty) tya h++ +[OfTy (slice_ty te)])) tyh
      (λ ks x, g ks (pctx_get (Khead SL tyb tya te) x))
      (λ ks x y, pctx_set (Khead SL tyb tya te) x (s ks (pctx_get (Khead SL tyb tya te) x) y))
      (λ ks x, o ks (pctx_get (Khead SL tyb tya te) x))
      (2 + c)
(* The element [k] from the end of the whole referent of a unique borrow of a slice (the
   from-end elaboration of [PjConstIndex k], as [pj_cindex_slice_end]). *)
| pu_cindex_uslice_end {𝔄 ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} (K: pctx (sliceₛ ℭ) 𝔄) κ
    (ty: type ℭ) k pjs (K': pctx 𝔅 ℭ) tyh g s o c :
    0 < k → PctxNoShr K → pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) →
    proj_unf E L (pctx_app K (Kidx ty (EndLength k) inhabitant PHole))
      pjs ty K' tyh g s o c →
    proj_unf E L K (PjConstIndex k :: pjs) (slice_ty ty)
      (Kidx ty (EndLength k) inhabitant K') tyh
      (λ ks xs, g ks (xs !!! (length xs - k)))
      (λ ks xs y, <[length xs - k := s ks (xs !!! (length xs - k)) y]> xs)
      (λ ks xs, k ≤ length xs ∧ o ks (xs !!! (length xs - k)))
      (8 + c)
(* An element of the slice pointee of a root box ([Box<[T]>]), at a runtime index and at a
   constant index ([proj_index_oslice_unfold]). *)
| pu_index_oslice {ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} m (ty: type ℭ) pi pjs (K': pctx 𝔅 ℭ)
    tyh g s o c :
    proj_unf E L (pctx_app (POwn m PHole) (Kidx ty (VariableLength pi) inhabitant PHole))
      pjs ty K' tyh g s o c →
    proj_unf E L (POwn m PHole) (PjIndex pi :: pjs) (slice_ty ty)
      (Kidx ty (VariableLength pi) inhabitant K') tyh
      (λ ks xs, g (tail ks) (xs !!! hd 0 ks))
      (λ ks xs y, <[hd 0 ks := s (tail ks) (xs !!! hd 0 ks) y]> xs)
      (λ ks xs, hd 0 ks < length xs ∧ o (tail ks) (xs !!! hd 0 ks))
      (6 + c)
| pu_cindex_oslice {ℭ 𝔅} `{!Sized ℭ} `{!Inhabited (~~ℭ)} m (ty: type ℭ) k pjs (K': pctx 𝔅 ℭ)
    tyh g s o c :
    proj_unf E L (pctx_app (POwn m PHole) (Kidx ty (ConstLength k) inhabitant PHole))
      pjs ty K' tyh g s o c →
    proj_unf E L (POwn m PHole) (PjConstIndex k :: pjs) (slice_ty ty)
      (Kidx ty (ConstLength k) inhabitant K') tyh
      (λ ks xs, g ks (xs !!! k)) (λ ks xs y, <[k := s ks (xs !!! k) y]> xs)
      (λ ks xs, k < length xs ∧ o ks (xs !!! k))
      (6 + c).
```

**`pctx_meq`** — the value after the folding back: the metadata of the unfolded unique borrows may change (`x' = x` without them, by computation) *(typing/place_proj.v:1373)*
```coq
Fixpoint pctx_meq {𝔅 ℭ} (K': pctx 𝔅 ℭ) : ∀ {𝔄}, pctx ℭ 𝔄 → ~~𝔄 → ~~𝔄 → Prop :=
  match K' in pctx 𝔅 ℭ return ∀ {𝔄}, pctx ℭ 𝔄 → ~~𝔄 → ~~𝔄 → Prop with
  | PHole => λ _ _ x x', x' = x
  | GPField Lay u lb K'' la => λ _ K, pctx_meq K'' (pctx_app K (GPField Lay u lb PHole la))
  | GPOwn b n K'' => λ _ K, pctx_meq K'' (pctx_app K (GPOwn b n PHole))
  | PSum EL tyl i w K'' => λ _ K, pctx_meq K'' (pctx_app K (PSum EL tyl i w PHole))
  | PUnionF UL tyl os i w K'' => λ _ K, pctx_meq K'' (pctx_app K (PUnionF UL tyl os i w PHole))
  | PUniq κ K'' => λ _ K x x', ∃ x1 d g idx, pctx_meq K'' (pctx_app K (PUniq κ PHole)) x x1 ∧
      x' = pctx_set K x1 (uniq_bor_set_meta (pctx_get K x1) d g idx)
  | PShr _ _ => λ _ _ x x', x' = x
  | PResUniq κ K'' => λ _ K, pctx_meq K'' (pctx_app K (PResUniq κ PHole))
  | PConcatL K'' r px => λ _ K, pctx_meq K'' (pctx_app K (PConcatL PHole r px))
  | PConcatR l K'' px => λ _ K, pctx_meq K'' (pctx_app K (PConcatR l PHole px))
  | PElem w K'' => λ _ K, pctx_meq K'' (pctx_app K (PElem w PHole))
  | PAsSlice n ty K'' => λ _ K, pctx_meq K'' (pctx_app K (PAsSlice n ty PHole))
  | POpened ty κo κl K'' => λ _ K, pctx_meq K'' (pctx_app K (POpened ty κo κl PHole))
  | PAsArray k ty w K'' => λ _ K, pctx_meq K'' (pctx_app K (PAsArray k ty w PHole))
  | PSliceAt lt px w K'' => λ _ K, pctx_meq K'' (pctx_app K (PSliceAt lt px w PHole))
  end.
```

**`proj_rd`** — the case of the read at a projection: an unblocked leaf `OfTy T` unfolded along `pjs` by `proj_unf` (`prd_unf`; the value of the place may change as `pctx_meq K' K`), or a leaf that is shared at some `α` without change (`pctx_sleaf E L K α lt T lt`: a shared-blocked leaf `ShrBlocked T β`, a leaf below a shared reference or in a view), read through its shared view along `proj_ctx` (`prd_shr`; the value unchanged); with the number `c` of leading `Skip`s the read needs *(typing/place_proj_rules.v:1235)*
```coq
Inductive proj_rd (E: elctx) (L: llctx) {𝔄 ℭ} (K: pctx ℭ 𝔄) : lty ℭ → list proj → type ℭ →
    ∀ {𝔅}, pctx 𝔅 ℭ → type 𝔅 → (list nat → ~~ℭ → ~~𝔅) → (list nat → ~~ℭ → Prop) →
    (~~𝔄 → ~~𝔄 → Prop) → nat → Prop :=
| prd_unf pjs (T: type ℭ) {𝔅} (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o k :
    proj_unf E L K pjs T K' ty g s o k →
    lctx_lft_alive E L (pctx_lft (pctx_app K K')) →
    proj_rd E L K (OfTy T) pjs T K' ty g o (pctx_meq K' K) (k + S k)
| prd_shr α (lt: lty ℭ) pjs (T: type ℭ) {𝔅} (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o :
    proj_ctx pjs T K' ty g s o → pctx_shr_bor_ok K →
    pctx_sleaf E L K α lt T lt →
    lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L (pctx_lft (PShr α K')) →
    proj_rd E L K lt pjs T K' ty g o (λ x x', x' = x) (S (lty_num_skips lt)).
```

**`type_read_proj_instr`** — copying the value at a projection, by the case of the leaf (`proj_rd`); the place type unchanged and the leaf not blocked, the index elements given back; one read at the address of the place of the projection, program `skips n (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))` (`c ≤ n`; the unfolding and the folding back are ghost) *(typing/place_proj_rules.v:1260)*
```coq
Lemma type_read_proj_instr {𝔄 ℭ 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K} (lt: lty ℭ) pjs
    (T: type ℭ) (K': pctx 𝔅 ℭ) (ty: type 𝔅) g o m c n e :
  proj_rd E L K lt pjs T K' ty g o m c →
  Copy ty →
  lctx_lft_alive E L (ty_lft ty) →
  skips n (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))%E = e →
  c ≤ n →
  typed_instr E L I
    (p ◁ₗ pctx_plug K lt +:: idx_tctx (proj_paths pjs))
    e
    (λ v, v ◁ᵥ ty +:: p ◁ₗ pctx_plug K lt +:: idx_tctx (proj_paths pjs))
    (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
      ∀ x1, m x.1 x1 → post (g (idx_vals zs) (pctx_get K x.1) -:: (x1, x.2) -:: zs) mask π).
```

**`type_read_proj_ushrblk_instr`** — copying the value at a projection inside a shared-blocked compound place (`ShrBlocked lt β`, also with unfolded boxes and unions): the value read is the projection of a shared value of the place (`prfn_sval`) *(typing/place_proj_rules.v:775)*
```coq
Lemma type_read_proj_ushrblk_instr {𝔄 ℭ 𝔅} `{!Sized ℭ} E L I p (K: pctx ℭ 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt: lty ℭ) β α pjs (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
  proj_ctx pjs (lty_fold lt) K' ty g s o →
  lty_ofty lt = false →
  lctx_lft_incl E L α β →
  lctx_lft_alive E L (pctx_lft K) →
  Copy ty →
  lctx_lft_alive E L (ty_lft ty) →
  lctx_lft_alive E L (pctx_lft (PShr α K')) →
  skips 1 (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))%E = e →
  typed_instr E L I
    (p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
    e
    (λ v, v ◁ᵥ ty +:: p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
    (λ post '(x -:: zs), λ mask π,
      ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        o (idx_vals zs) y ∧ post (g (idx_vals zs) y -:: x -:: zs) mask π).
```

**`type_share_proj_ushrblk_instr`** — sharing a subplace at a projection inside a shared-blocked compound place (`ShrBlocked lt β`, also with nested unique borrows, unfolded boxes and unions): the new reference is at the projection of a shared value of the place (`prfn_sval`) *(typing/place_proj_rules.v:837)*
```coq
Lemma type_share_proj_ushrblk_instr {𝔄 ℭ 𝔅} `{!Sized ℭ} E L I p (K: pctx ℭ 𝔄) `{!PctxNoShr K}
    `{!PctxVRoot K} (lt: lty ℭ) β α pjs (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
  proj_ctx pjs (lty_fold lt) K' ty g s o →
  pctx_shr_bor_ok (PShr α K') →
  lty_ofty lt = false →
  lctx_lft_incl E L α β →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_incl E L α (pctx_blft (PShr α K')) →
  lctx_lft_alive E L (pctx_lft (PShr α K')) →
  skips 1 (&ˢ (pe_ptr (proj_place K K' p)))%E = e →
  typed_instr E L I
    (p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
    e
    (λ v, v ◁ᵥ &shr{α} ty +:: p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
    (λ post '(x -:: zs), λ mask π,
      ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
        o (idx_vals zs) y ∧
        post ((pctx_vloc (PShr α K') (lty_size (OfTy ty))
                (pctx_vloc K (lty_size (ShrBlocked lt β)) x.1, y),
              g (idx_vals zs) y) -:: x -:: zs) mask π).
```

**`pctx_agree`** — two values agree along a place context: the same locations of the pointers on the way to the hole (boxes, shared references, unique borrows) and the same value at the hole *(typing/place_proj_rules.v:909)*
```coq
Fixpoint pctx_agree {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → ~~𝔄 → Prop :=
  match K in pctx 𝔅 𝔄 return ~~𝔄 → ~~𝔄 → Prop with
  | PHole => λ y x, y = x
  | GPField _ _ _ K _ => λ y x, pctx_agree K (phd (psepr y)) (phd (psepr x))
  | GPOwn _ _ K => λ y x, y.1.1 = x.1.1 ∧ pctx_agree K y.2 x.2
  | PShr _ K => λ y x, y.1 = x.1 ∧ pctx_agree K y.2 x.2
  | PUniq _ K | PResUniq _ K => λ y x, uniq_bor_thin_ptr y = uniq_bor_thin_ptr x ∧
      pctx_agree K (uniq_bor_current y) (uniq_bor_current x)
  | _ => λ y x, y = x
  end.
```

**`lty_sagree`** — the shared values of a place (`prfn_sval` of its refinement) agree with its value along `K'` (`pctx_agree`): no nested unique borrow with a structured refinement and no unfolded union on the way to the hole or at it, except unique borrows as pointers on the way *(typing/place_proj_rules.v:1148)*
```coq
Definition lty_sagree {ℭ 𝔅} (lt: lty ℭ) (K': pctx 𝔅 ℭ) : Prop :=
  ∀ x ζm q y, prfn_sval (lty_rfn lt x ζm q) y → pctx_agree K' y x.
```

**`lty_sagree_shrin`** — an exactly shareable sized place (`lty_shrin`) agrees along any context *(typing/place_proj_rules.v:1151)*
```coq
Lemma lty_sagree_shrin {ℭ 𝔅} (lt: lty ℭ) (K': pctx 𝔅 ℭ) :
  lty_shrin lt →
  syn_sized ℭ →
  lty_sagree lt K'.
```

**`type_read_proj_ushrblk_exact_instr`** — `type_read_proj_ushrblk_instr` when the shared values of the place agree with its value along the projection (`lty_sagree`, e.g. a field beside or through an unfolded unique borrow): the value read is the projection of the value of the place *(typing/place_proj_rules.v:1163)*
```coq
Lemma type_read_proj_ushrblk_exact_instr {𝔄 ℭ 𝔅} `{!Sized ℭ} E L I p (K: pctx ℭ 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty ℭ) β α pjs (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
  proj_ctx pjs (lty_fold lt) K' ty g s o →
  lty_sagree lt K' →
  lty_ofty lt = false →
  lctx_lft_incl E L α β →
  lctx_lft_alive E L (pctx_lft K) →
  Copy ty →
  lctx_lft_alive E L (ty_lft ty) →
  lctx_lft_alive E L (pctx_lft (PShr α K')) →
  skips 1 (!ᶜ{ty_mty ty} (pe_addr (proj_place K K' p)))%E = e →
  typed_instr E L I
    (p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
    e
    (λ v, v ◁ᵥ ty +:: p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
    (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
      post (g (idx_vals zs) (pctx_get K x.1) -:: x -:: zs) mask π).
```

**`type_share_proj_ushrblk_exact_instr`** — `type_share_proj_ushrblk_instr` when the shared values of the place agree with its value along the projection (`lty_sagree`): the new reference is at the projection of the value of the place, at its location *(typing/place_proj_rules.v:1186)*
```coq
Lemma type_share_proj_ushrblk_exact_instr {𝔄 ℭ 𝔅} `{!Sized ℭ} E L I p (K: pctx ℭ 𝔄)
    `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty ℭ) β α pjs (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
  proj_ctx pjs (lty_fold lt) K' ty g s o →
  lty_sagree lt K' →
  pctx_shr_bor_ok (PShr α K') →
  lty_ofty lt = false →
  lctx_lft_incl E L α β →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_incl E L α (pctx_blft (PShr α K')) →
  lctx_lft_alive E L (pctx_lft (PShr α K')) →
  skips 1 (&ˢ (pe_ptr (proj_place K K' p)))%E = e →
  typed_instr E L I
    (p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
    e
    (λ v, v ◁ᵥ &shr{α} ty +:: p ◁ₗ pctx_plug K (ShrBlocked lt β) +:: idx_tctx (proj_paths pjs))
    (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
      post ((pctx_vloc (PShr α K') (lty_size (OfTy ty))
              (pctx_vloc K (lty_size (ShrBlocked lt β)) x.1, pctx_get K x.1),
            g (idx_vals zs) (pctx_get K x.1)) -:: x -:: zs) mask π).
```

**`type_write_proj_instr`** — a same-type write at a projection; one write at the address of the place of the projection, program `skips n (pe_addr (proj_place K K' p) <-{ty_mty ty} pb)` (`k + S (S (pctx_dlev (pctx_app K K')) * k) ≤ n`) *(typing/place_proj_rules.v:223)*
```coq
Lemma type_write_proj_instr {𝔄 ℭ 𝔅} E L I p pb (K: pctx ℭ 𝔄) `{!PctxVRoot K} `{!PctxUExcl K} pjs
    (T: type ℭ) (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o k n Φ e :
  proj_unf E L K pjs T K' ty g s o k →
  PctxNoShr (pctx_app K K') →
  resolve E L ty Φ →
  lctx_lft_alive E L (pctx_lft (pctx_app K K')) →
  skips n (pe_addr (proj_place K K' p) <-{ty_mty ty} pb)%E = e →
  k + S (S (pctx_dlev (pctx_app K K')) * k) ≤ n →
  typed_instr E L I
    (p ◁ₗ pctx_plug K (OfTy T) +:: pb ◁ᵥ ty +:: idx_tctx (proj_paths pjs))
    e
    (λ _, p ◁ₗ pctx_plug K (OfTy T) +:: idx_tctx (proj_paths pjs))
    (λ post '(x -:: b -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
      (Φ (g (idx_vals zs) (pctx_get K x.1)) π → ∀ fb, syn_sbytes b fb →
       ∀ x1, pctx_meq K' K (pctx_bset (pctx_app K K')
           (pctx_set K x.1 (s (idx_vals zs) (pctx_get K x.1) b)) 0 fb) x1 →
         post ((x1, x.2) -:: zs) mask π)).
```

**`type_share_proj_instr`** — a shared borrow at a projection blocking the whole leaf (`K[ShrBlocked T α]`; also a shared-blocked leaf, or a leaf below a shared reference, unchanged; the leaf may be unsized as for `type_share_place_instr`, `pctx_shr_bor_ok`; the place below the new reference too, on a tail path or a right part of a split slice of the view, `pctx_shr_bor_ok (PShr α K')`); one shared borrow of the place of the projection, program `skips (S (lty_num_skips lt)) (&ˢ (pe_ptr (proj_place K K' p)))` *(typing/place_proj_rules.v:648)*
```coq
Lemma type_share_proj_instr {𝔄 ℭ 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K} α (lt lt': lty ℭ)
    pjs (T: type ℭ) (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o e :
  proj_ctx pjs T K' ty g s o →
  pctx_shr_bor_ok K →
  pctx_shr_bor_ok (PShr α K') →
  pctx_sleaf E L K α lt T lt' →
  lctx_lft_incl E L α (pctx_blft K) →
  lctx_lft_alive E L (pctx_lft K) →
  lctx_lft_incl E L α (pctx_blft (PShr α K')) →
  lctx_lft_alive E L (pctx_lft (PShr α K')) →
  skips (S (lty_num_skips lt)) (&ˢ (pe_ptr (proj_place K K' p)))%E = e →
  typed_instr E L I
    (p ◁ₗ pctx_plug K lt +:: idx_tctx (proj_paths pjs))
    e
    (λ v, v ◁ᵥ &shr{α} ty +:: p ◁ₗ pctx_plug K lt' +:: idx_tctx (proj_paths pjs))
    (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
      post ((pctx_vloc (PShr α K') (lty_size (OfTy ty))
              (pctx_vloc K (lty_size lt) x.1, pctx_get K x.1),
            g (idx_vals zs) (pctx_get K x.1)) -:: x -:: zs) mask π).
```

**`type_borrow_proj_instr`** — a mutable borrow at a projection blocking the whole leaf (`K[UniqBlocked T α]`): the leaf reborrowed, the reborrow reborrowed at `pjs` and given up *(typing/place_proj_rules.v:518)*
```coq
Lemma type_borrow_proj_instr {𝔄 ℭ 𝔅} E L I p (K: pctx ℭ 𝔄) `{!PctxVRoot K} α pjs (T: type ℭ)
    (K': pctx 𝔅 ℭ) (ty: type 𝔅) g s o k n e :
  proj_unf E L (PUniq α PHole) pjs T K' ty g s o k →
  pctx_uniq_bor_ok K →
  pctx_uniq_bor_ok (PUniq α K') →
  PctxNoShr K →
  elctx_sat E L (ty_outlives_E T α) →
  lctx_lft_incl E L α (pctx_blft K) →
  lctx_lft_alive E L (pctx_lft K ⊓ pctx_balv K α) →
  PctxNoShr (PUniq α K') →
  elctx_sat E L (ty_outlives_E ty α) →
  lctx_lft_incl E L α (pctx_blft (PUniq α K')) →
  lctx_lft_alive E L α →
  skips n (&ᵘ (pe_ptr (proj_place K K' p)))%E = e →
  k + 6 ≤ n →
  typed_instr E L I
    (p ◁ₗ pctx_plug K (OfTy T) +:: idx_tctx (proj_paths pjs))
    e
    (λ v, v ◁ᵥ &uniq{α} ty +:: p ◁ₗ pctx_plug K (UniqBlocked T α) +:: idx_tctx (proj_paths pjs))
    (λ post '(x -:: zs), λ mask π, o (idx_vals zs) (pctx_get K x.1) ∧
      ∀ (mw: ~~ (uniq_borₛ ℭ)) (me: ~~ (uniq_borₛ 𝔅)),
        uniq_bor_current mw = pctx_get K x.1 →
        uniq_bor_current me = g (idx_vals zs) (pctx_get K x.1) →
        uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug K' (UniqBlocked ty α))
          (pctx_get K x.1) [(pctx_vpath (PUniq α K'), uniq_bor_ξi me)] []) π →
        post (me -:: (x.1, (pctx_vpath K, uniq_bor_ξi mw) :: x.2) -:: zs) mask π).
```

**`type_borrow_proj_root_instr`** — the root form: a unique borrow value reborrowed at a projection and given up *(typing/place_proj_rules.v:479)*
```coq
Lemma type_borrow_proj_root_instr {𝔄 𝔅} E L I w α pjs (T: type 𝔄) (K': pctx 𝔅 𝔄) (ty: type 𝔅)
    g s o k n e :
  proj_unf E L (PUniq α PHole) pjs T K' ty g s o k →
  pctx_uniq_bor_ok (PUniq α K') →
  PctxNoShr (PUniq α K') →
  elctx_sat E L (ty_outlives_E ty α) →
  lctx_lft_incl E L α (pctx_blft (PUniq α K')) →
  lctx_lft_alive E L α →
  skips n (&ᵘ (pe_ptr (proj_place (PUniq α PHole) K' w)))%E = e →
  k + 4 ≤ n →
  typed_instr E L I
    (w ◁ᵥ &uniq{α} T +:: idx_tctx (proj_paths pjs))
    e
    (λ v, v ◁ᵥ &uniq{α} ty +:: idx_tctx (proj_paths pjs))
    (λ post '(mw -:: zs), λ mask π, o (idx_vals zs) (uniq_bor_current mw) ∧
      ∀ me: ~~ (uniq_borₛ 𝔅), uniq_bor_current me = g (idx_vals zs) (uniq_bor_current mw) →
        uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug K' (UniqBlocked ty α))
          (uniq_bor_current mw) [(pctx_vpath (PUniq α K'), uniq_bor_ξi me)] []) π →
        post (me -:: zs) mask π).
```

### Drop elaboration

A drop function receives a droppable borrow of the value it drops (`&uniq_droppable{κ} ty`): it may move the value out and dispose of its parts, and the lender gets back only the memory of the value: the place is drop-blocked (`DropBlocked ty κ`) and becomes moved-out (`Moved ty`) when `κ` ends, at the same type, so that the borrow works at any owned position (also below enums). A box of uninitialized memory of any layout is freed by `type_delete_own_uninit_instr`; `drop_box_fn lm` does this through a droppable borrow. A drop function whose type has a live list (`drop_fn_ty`) may be called after the lifetimes of the dropped type have ended: the call needs only the lifetime of the borrow. The rules that drop whole places are in "Basic drops".

**`uniq_drop_ty`** — `&uniq_droppable{κ} ty`: a unique borrow whose lender gets back only the memory of the referent (which may embed cells); its value (`at_thin_ptrₛ 𝔄`) is the address and the current value of the referent, whose ownership is outside the borrow and is never given back; no final value, no prophecy variable (a one-shot full borrow of the exact contents) *(typing/uniq_drop.v:85)*
```coq
Program Definition uniq_drop_ty {𝔄} (κ: lft) (ty: type 𝔄) : type (uniq_dropₛ 𝔄) := …
```

**`uniq_drop_resolve`** — a droppable borrow is resolved with nothing *(typing/uniq_drop.v:194)*
```coq
Lemma uniq_drop_resolve {𝔄} E L κ (ty: type 𝔄) :
  resolve E L (&uniq_droppable{κ} ty) (const (const True)).
```

**`type_borrow_droppable_place_instr`** — a droppable borrow of a sized leaf at any owned position (sums allowed, cells and zero-sized types allowed), at any lifetime `α`: the hole becomes `DropBlocked ty α`, at the same value; the unions of the path have no valid sibling of the hole's field (`PctxUExcl K`, as `unblock_tctx_oplace_drop`) *(typing/uniq_drop.v:265)*
```coq
Lemma type_borrow_droppable_place_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (b: bool) n (K: pctx 𝔅 𝔄)
    `{!PctxOwnedPath K} `{!PctxUExcl K} α (ty: type 𝔅) :
  typed_instr E L I
    +[p ◁ₗown{n} pctx_plug K (OfTy ty)]
    (&ᵘ (pctx_vptr (GPOwn b n K) p))
    (λ w, +[w ◁ᵥ &uniq_droppable{α} ty; p ◁ₗown{n} pctx_plug K (DropBlocked ty α)])
    (λ post '-[x], λ mask π, ∀ l, post -[(l, pctx_get K x.1.2); x] mask π).
```

**`type_borrow_droppable_box_instr`** — the same for a box whose pointee has been dropped (`OwnPtrLty m (Moved t)`): the borrower gets a box of uninitialized memory of the layout of the pointee (to free it); the hole becomes `DropBlocked (own_ty m t) α` (also with `PctxUExcl K`) *(typing/uniq_drop.v:377)*
```coq
Lemma type_borrow_droppable_box_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (b: bool) n (K: pctx (boxₛ 𝔅) 𝔄)
    `{!PctxOwnedPath K} `{!PctxUExcl K} α m (t: type 𝔅) :
  m = syn_bsize 𝔅 →
  typed_instr E L I
    +[p ◁ₗown{n} pctx_plug K (OwnPtrLty m (Moved t))]
    (&ᵘ (pctx_vptr (GPOwn b n K) p))
    (λ w, +[w ◁ᵥ &uniq_droppable{α} (box_ty (uninit (syn_ulm 𝔅)));
            p ◁ₗown{n} pctx_plug K (DropBlocked (own_ty m t) α)])
    (λ post '-[x], λ mask π, ∀ y, post -[y; x] mask π).
```

**`type_udrop_move_instr`** — move the referent out of a droppable borrow, with its cells (the borrow is consumed; its lender gets back the memory, plain bytes) *(typing/uniq_drop.v:201)*
```coq
Lemma type_udrop_move_instr {𝔄} `{!Sized 𝔄} E L I κ (ty: type 𝔄) p :
  lctx_lft_alive E L κ →
  mty_nsafe (ty_mty ty) = 0 ∨ lctx_lft_alive E L (ty_lft ty) →
  typed_instr E L I
    +[p ◁ᵥ &uniq_droppable{κ} ty]
    (Load Na1Ord (ty_mty ty) p)
    (λ w, +[w ◁ᵥ ty])
    (λ post '-[a], post -[a.2]).
```

**`box_ty`** — `box_ty ty`: a box whose block has the size of `ty` (of the value, for an unsized `ty`) *(typing/uniq_drop.v:33)*
```coq
Notation box_ty ty := (own_ty (ty_bsize ty) ty).
```

**`box_size_expr`** — the size of the pointee of a box of `uninit lm`, from the metadata of the pointer (MiniRust's `ComputeSize`); for the layout of a trait object, the size in the vtable (owned by the uninitialized memory); `box_addr_expr` is its address (`ThinPtrOp`) *(typing/drop_box.v:31)*
```coq
Notation box_size_expr lm e :=
  (UnOp (SizeOfOp (lm_strategy (proj1_sig lm))) (UnOp MetaOp e%E))%E.
```

**`box_align_expr`** — the alignment of the pointee of a box of `uninit lm`, from the metadata of the pointer (MiniRust's `ComputeAlign`), with which it is freed *(typing/drop_box.v:33)*
```coq
Notation box_align_expr lm e :=
  (UnOp (AlignOfOp (lm_strategy (proj1_sig lm))) (UnOp MetaOp e%E))%E.
```

**`type_delete_own_uninit_instr`** — free a box of uninitialized memory of any layout metadata *(typing/drop_box.v:55)*
```coq
Lemma type_delete_own_uninit_instr E L I (lm: wf_ulm) p :
  typed_instr E L I
    +[p ◁ᵥ box_ty (uninit lm)]
    (new_delete.delete [box_size_expr lm p; box_align_expr lm p; box_addr_expr p])%E
    (λ _, +[])
    (λ post '-[_], post -[]).
```

**`drop_spec`** — the specification of a drop function: nothing but termination (`post ()`) *(typing/drop_box.v:125)*
```coq
Definition drop_spec {𝔄} : fn_spec [uniq_dropₛ 𝔄] unitₛ unitₛ :=
  λ _ post _ '-[_], λ mask π, post () mask π.
```

**`drop_fn_ty`** — a drop function of `ty` that does not need the lifetimes of `ty` (Rust's `#[may_dangle] T`): only the lifetime `κ` of the droppable borrow is live *(typing/drop_box.v:128)*
```coq
Definition drop_fn_ty {𝔄} (ty: type 𝔄) : type (exec_funₛ unitₛ) :=
  (fn<κ>(live [κ]; ∅; &uniq_droppable{κ} ty) → ())%T drop_spec.
```

**`drop_fn_live_ty`** — a drop function of `ty` with the implied bounds (`κ ⊑ ty_lft ty`, `ϝ ⊑ ty_lft ty`) *(typing/drop_box.v:131)*
```coq
Definition drop_fn_live_ty {𝔄} (ty: type 𝔄) : type (exec_funₛ unitₛ) :=
  (fn<κ>(∅; &uniq_droppable{κ} ty) → ())%T drop_spec.
```

**`drop_fn_ty_live`** — a dangling drop function is one with the implied bounds *(typing/drop_box.v:135)*
```coq
Lemma drop_fn_ty_live {𝔄} (ty: type 𝔄) E L :
  subtype E L (drop_fn_ty ty) (drop_fn_live_ty ty) idₛ.
```

**`drop_fn_ptr_live`** — a pointer to a dangling drop function is a pointer to one with the implied bounds *(typing/drop_box.v:144)*
```coq
Lemma drop_fn_ptr_live {𝔄} (ty: type 𝔄) E L :
  subtype E L (fn_ptr_ty (drop_fn_ty ty)) (fn_ptr_ty (drop_fn_live_ty ty)) idₛ.
```

**`drop_unwind_spec`** — the specification of a drop function that may unwind: termination on both paths (`post () ∧ post_u`) *(typing/drop_box.v:148)*
```coq
Definition drop_unwind_spec {𝔄} : fn_spec [uniq_dropₛ 𝔄] unitₛ unitₛ :=
  λ _ post post_u _, λ mask π, post () mask π ∧ post_u mask π.
```

**`drop_glue_fn_ty`** — the drop glue of `ty`: a drop function that may unwind, with the implied bounds *(typing/drop_box.v:151)*
```coq
Definition drop_glue_fn_ty {𝔄} (ty: type 𝔄) : type (exec_funₛ unitₛ) :=
  (fn↯<κ>(∅; &uniq_droppable{κ} ty) → ())%T drop_unwind_spec.
```

**`drop_glue_dangle_fn_ty`** — the same, dangling (only the lifetime of the droppable borrow is live) *(typing/drop_box.v:154)*
```coq
Definition drop_glue_dangle_fn_ty {𝔄} (ty: type 𝔄) : type (exec_funₛ unitₛ) :=
  (fn↯<κ>(live [κ]; ∅; &uniq_droppable{κ} ty) → ())%T drop_unwind_spec.
```

**`drop_fn_ty_glue`** — a dangling drop function is dangling drop glue *(typing/drop_box.v:157)*
```coq
Lemma drop_fn_ty_glue {𝔄} (ty: type 𝔄) E L :
  subtype E L (drop_fn_ty ty) (drop_glue_dangle_fn_ty ty) idₛ.
```

**`drop_fn_live_ty_glue`** — a drop function with the implied bounds is drop glue *(typing/drop_box.v:161)*
```coq
Lemma drop_fn_live_ty_glue {𝔄} (ty: type 𝔄) E L :
  subtype E L (drop_fn_live_ty ty) (drop_glue_fn_ty ty) idₛ.
```

**`typed_val_drop_glue_dangle`** — the same for function values (dangling) *(typing/drop_box.v:165)*
```coq
Lemma typed_val_drop_glue_dangle {𝔄} (ty: type 𝔄) f a :
  typed_val f (drop_fn_ty ty) a →
  typed_val f (drop_glue_dangle_fn_ty ty) a.
```

**`typed_val_drop_glue`** — the same for function values (implied bounds) *(typing/drop_box.v:169)*
```coq
Lemma typed_val_drop_glue {𝔄} (ty: type 𝔄) f a :
  typed_val f (drop_fn_live_ty ty) a →
  typed_val f (drop_glue_fn_ty ty) a.
```

**`drop_box_spec`** — the specification of the function that frees a box: termination on both paths (`post () ∧ post_u`) *(typing/drop_box.v:185)*
```coq
Definition drop_box_spec (lm: wf_ulm) : fn_spec [uniq_dropₛ (boxₛ (uninit_lmₛ lm))] unitₛ unitₛ :=
  λ _ post post_u '-[_], λ mask π, post () mask π ∧ post_u mask π.
```

**`drop_box_fn_ty`** — the type of the function that frees a box of `uninit lm`: it takes `&uniq_droppable{κ} (box_ty (uninit lm))` and may unwind *(typing/drop_box.v:188)*
```coq
Definition drop_box_fn_ty (lm: wf_ulm) : type (exec_funₛ unitₛ) :=
  (fn↯<κ>(∅; &uniq_droppable{κ} (box_ty (uninit lm))) → ())%T (drop_box_spec lm).
```

**`drop_box_fn`** — moves the box out of the droppable borrow and frees it *(typing/drop_box.v:191)*
```coq
Definition drop_box_fn (lm: wf_ulm) : val :=
  fn: ["b"] :=
    let: "bx" := Load Na1Ord (ty_mty (box_ty (uninit lm))) "b" in
    new_delete.delete [box_size_expr lm "bx"; box_align_expr lm "bx"; box_addr_expr "bx"];;
    let: "r" := MkTuple [] in
    return: ["r"].
```

**`drop_box_fn_nounwind_type`** — `drop_box_fn lm` does not unwind: it has the type `drop_fn_live_ty (box_ty (uninit lm))` *(typing/drop_box.v:198)*
```coq
Lemma drop_box_fn_nounwind_type lm :
  typed_val (drop_box_fn lm) (drop_fn_live_ty (box_ty (uninit lm))) (drop_box_fn lm, ()).
```

**`drop_box_fn_type`** — so it has the type `drop_box_fn_ty lm` (`typed_val_fn_unwind`) *(typing/drop_box.v:226)*
```coq
Lemma drop_box_fn_type lm : typed_val (drop_box_fn lm) (drop_box_fn_ty lm) (drop_box_fn lm, ()).
```

**`drop_box_forget_fn`** — frees a box and forgets its pointee (the drop of `Box<T>` for a `T` without drop glue) *(typing/drop_box.v:241)*
```coq
Definition drop_box_forget_fn {𝔄} (ty: type 𝔄) : val :=
  fn: ["b"] :=
    let: "bx" := Load Na1Ord (ty_mty (box_ty ty)) "b" in
    (#☠;; new_delete.delete [ #(Z.of_nat (ty_bsize ty)); #(Z.of_nat (ty_align ty)); "bx"]);;
    let: "r" := MkTuple [] in
    return: ["r"].
```

**`drop_box_forget_fn_type`** — `drop_box_forget_fn ty` is a dangling drop function of `box_ty ty`, e.g. of `Box<&'a i32>` *(typing/drop_box.v:248)*
```coq
Lemma drop_box_forget_fn_type {𝔄} `{!Sized 𝔄} (ty: type 𝔄) :
  typed_val (drop_box_forget_fn ty) (drop_fn_ty (box_ty ty)) (drop_box_forget_fn ty, ()).
```

**`drop_box_glue_fn`** — the drop glue of `Box<T>` from a drop function `fT` of `T`: the pointee dropped through a droppable borrow at a local lifetime, then the box freed *(typing/drop_box.v:298)*
```coq
Definition drop_box_glue_fn {𝔄} (ty: type 𝔄) (fT: val) : val :=
  fn: ["b"] :=
    let: "bx" := Load Na1Ord (ty_mty (box_ty ty)) "b" in
    Newlft;;
    let: "p" := &ᵘ (pe_ptr ((PEVal "bx") .*{𝔄})) in
    let: "f" := fT in
    letcall: "u" := "f" ["p"] in
    Endlft;;
    (#☠;; new_delete.delete [ #(Z.of_nat (ty_bsize ty)); #(Z.of_nat (ty_align ty)); "bx"]);;
    return: ["u"].
```

**`drop_box_glue_fn_type`** — it is dangling if `fT` is *(typing/drop_box.v:309)*
```coq
Lemma drop_box_glue_fn_type {𝔄} `{!Sized 𝔄} (ty: type 𝔄) fT tr :
  typed_val fT (drop_fn_ty ty) (fT, tr) →
  typed_val (drop_box_glue_fn ty fT) (drop_fn_ty (box_ty ty)) (drop_box_glue_fn ty fT, ()).
```

**`drop_box_glue_fn_live_type`** — and has the implied bounds if `fT` has *(typing/drop_box.v:357)*
```coq
Lemma drop_box_glue_fn_live_type {𝔄} `{!Sized 𝔄} (ty: type 𝔄) fT tr :
  typed_val fT (drop_fn_live_ty ty) (fT, tr) →
  typed_val (drop_box_glue_fn ty fT) (drop_fn_live_ty (box_ty ty)) (drop_box_glue_fn ty fT, ()).
```

Elaborated drops ([design_docs/elaborated-drop.md]): a drop tree (rustc's drop styles) says how each part of an owned place is dropped; every part is dropped in place and ends moved-out, so the place ends as `Moved` of its folded type. When a drop unwinds, the remaining parts are dropped in cleanup mode (a second unwind aborts) and the unwind continuation runs.

**`edt`** — drop trees: `EDead` (forgotten), `EStatic d f` (the drop glue `f`, dangling if `d`), `EOpenStruct` (the fields in order; also arrays), `EOpenEnum` (a switch on the variant), `EVariant i` (an enum of a known variant), `EOpenBox fb t` (the pointee along `t`, then the box freed by `fb`), `ECond f t` (rustc's conditional drop: along `t` if the drop flag `f` is set, otherwise nothing) *(typing/elaborated_drop.v:36)*
```coq
Inductive edt : syn_type → Type :=
| EDead {𝔄} : edt 𝔄
| EStatic {𝔄} (dangle: bool) (f: val) : edt 𝔄
| EOpenStruct {L 𝔄l} (ts: hlist edt 𝔄l) : edt (structₛ L 𝔄l)
| EOpenEnum {EL 𝔄l} (ts: hlist edt 𝔄l) : edt (enumₛ EL 𝔄l)
| EVariant {EL 𝔄l} (i: fin (length 𝔄l)) (t: edt (𝔄l !!ₗ i)) : edt (enumₛ EL 𝔄l)
| EOpenBox {𝔄} (fb: val) (t: edt 𝔄) : edt (boxₛ 𝔄)
(* A conditional drop (rustc's [DropStyle::Conditional]): if the drop flag [f] is set, the
   (initialized) leaf is dropped along [t]; otherwise nothing is done. *)
| ECond {𝔄} (f: val) (t: edt 𝔄) : edt 𝔄.
```

**`edt_unwinds`** — a tree may unwind: it has a drop glue or a box *(typing/elaborated_drop.v:75)*
```coq
Fixpoint edt_unwinds {𝔄} (t: edt 𝔄) : bool :=
  match t with
  | EDead => false
  | EStatic _ _ => true
  | EOpenStruct ts => (fix go {𝔄l} (ts: hlist edt 𝔄l) : bool :=
      match ts with +[] => false | t' +:: ts' => edt_unwinds t' || go ts' end) _ ts
  | EOpenEnum ts => (fix go {𝔄l} (ts: hlist edt 𝔄l) : bool :=
      match ts with +[] => false | t' +:: ts' => edt_unwinds t' || go ts' end) _ ts
  | EVariant _ t' => edt_unwinds t'
  | EOpenBox _ _ => true
  | ECond _ t' => edt_unwinds t'
  end.
```

**`edt_okk`** — the tree lines up with the place type, with the linked drop flags `Fs` and the unlinked flags `Fk` of known values: dead parts own their bytes, drop glues of sized leaves have drop-glue types (dangling, or with the implied bounds and the lifetimes of the type alive), opened boxes are unfolded boxes of sized pointees freed by a function of `drop_box_fn_ty`, conditional drops are maybe-moved leaves whose flag is in `Fs`, or at a flag known to be `true` in `Fk` (any place, dropped along the subtree) or `false` (a moved-out leaf); an opened enum at a sum place of a known variant uses only the subtree of that variant (`edt_ok_enum_known`) *(typing/elaborated_drop.v:439)*
```coq
Inductive edt_okk (E: elctx) (L: llctx) (Fs: list (val * dflag_id))
    (Fk: list (val * dflag_id * bool)) :
    ∀ {𝔄}, edt 𝔄 → lty 𝔄 → Prop :=
| edt_ok_dead {𝔄} `{!Sized 𝔄} (lt: lty 𝔄) : lty_forget lt → edt_okk E L Fs Fk EDead lt
| edt_ok_static_dangle {𝔄} `{!Sized 𝔄} (ty: type 𝔄) f :
    typed_val f (drop_glue_dangle_fn_ty ty) (f, ()) → edt_okk E L Fs Fk (EStatic true f) (OfTy ty)
| edt_ok_static_live {𝔄} `{!Sized 𝔄} (ty: type 𝔄) f :
    typed_val f (drop_glue_fn_ty ty) (f, ()) → elctx_sat E L (ty_E ty) →
    lctx_lft_alive E L (ty_lft ty) → edt_okk E L Fs Fk (EStatic false f) (OfTy ty)
| edt_ok_struct {Lay 𝔄l} (ts: hlist edt 𝔄l) (lts: hlist lty 𝔄l) :
    edt_oksk E L Fs Fk ts lts → edt_okk E L Fs Fk (EOpenStruct (L:=Lay) ts) (StructLty Lay lts)
| edt_ok_enum {EL 𝔄l} (ts: hlist edt 𝔄l) (tyl: typel 𝔄l) (ws: plist (~~) 𝔄l) :
    (∀ i, edt_okk E L Fs Fk (ts +!! i) (OfTy (tyl +!! i))) →
    edt_okk E L Fs Fk (EOpenEnum (EL:=EL) ts) (OfTy (enum_ty EL tyl))
(* An enum at any variant ([design_docs/multi-variant-sum.md], §3.6): its discriminant can be
   read ([sumany_discr]). *)
| edt_ok_enum_any {EL 𝔄l} (ts: hlist edt 𝔄l) (lts: hlist lty 𝔄l) (ws: plist (~~) 𝔄l) :
    sumany_discr EL lts → (∀ i, edt_okk E L Fs Fk (ts +!! i) (lts +!! i)) →
    edt_okk E L Fs Fk (EOpenEnum (EL:=EL) ts) (SumAnyLty EL lts)
(* An opened enum at a known variant [i]: the switch takes branch [i]; the discriminant can be
   read from the rest of the bytes of the variant, or with the payload if it owns its bytes. *)
| edt_ok_enum_known {EL 𝔄l} (ts: hlist edt 𝔄l) (tyl: typel 𝔄l) (i: fin (length 𝔄l))
    (w: ~~ (𝔄l !!ₗ i)) (lt: lty (𝔄l !!ₗ i)) :
    discr_rest EL 𝔄l i ∨ lty_forget lt → edt_okk E L Fs Fk (ts +!! i) lt →
    edt_okk E L Fs Fk (EOpenEnum (EL:=EL) ts) (SumLty EL tyl i lt)
| edt_ok_variant {EL 𝔄l} (tyl: typel 𝔄l) (i: fin (length 𝔄l)) (w: ~~ (𝔄l !!ₗ i))
    (t: edt (𝔄l !!ₗ i)) (lt: lty (𝔄l !!ₗ i)) :
    edt_okk E L Fs Fk t lt → edt_okk E L Fs Fk (EVariant (EL:=EL) i t) (SumLty EL tyl i lt)
| edt_ok_box {𝔅} `{!Sized 𝔅} m (fb: val) (t: edt 𝔅) (lt: lty 𝔅) :
    m = syn_bsize 𝔅 → typed_val fb (drop_box_fn_ty (syn_ulm 𝔅)) (fb, ()) → edt_okk E L Fs Fk t lt →
    edt_okk E L Fs Fk (EOpenBox fb t) (OwnPtrLty m lt)
(* A maybe-moved leaf whose flag [f] (named [φ]) is in [Fs] ([design_docs/maybe-moved.md],
   §4.8): the initialized leaf is dropped along [t]. *)
| edt_ok_cond {𝔄} `{!Sized 𝔄} (f: val) φ (t: edt 𝔄) (ty: type 𝔄) :
    (f, φ) ∈ Fs → edt_okk E L Fs Fk t (OfTy ty) → edt_okk E L Fs Fk (ECond f t) (MaybeMoved φ ty)
(* A conditional drop at a flag [f] known to be [true] (in [Fk]): the place is dropped along [t]. *)
| edt_ok_cond_known_true {𝔄} `{!Sized 𝔄} (f: val) φ (t: edt 𝔄) (lt: lty 𝔄) :
    (f, φ, true) ∈ Fk → edt_okk E L Fs Fk t lt → edt_okk E L Fs Fk (ECond f t) lt
(* A conditional drop at a flag [f] known to be [false] (in [Fk]): the place is moved-out. *)
| edt_ok_cond_known_false {𝔄} `{!Sized 𝔄} (f: val) φ (t: edt 𝔄) (ty: type 𝔄) :
    (f, φ, false) ∈ Fk → edt_okk E L Fs Fk (ECond f t) (Moved ty)
with edt_oksk (E: elctx) (L: llctx) (Fs: list (val * dflag_id))
    (Fk: list (val * dflag_id * bool)) :
    ∀ {𝔄l}, hlist edt 𝔄l → hlist lty 𝔄l → Prop :=
| edt_oks_nil : edt_oksk E L Fs Fk +[] +[]
| edt_oks_cons {𝔄 𝔄l} (t: edt 𝔄) (ts: hlist edt 𝔄l) (lt: lty 𝔄) (lts: hlist lty 𝔄l) :
    edt_okk E L Fs Fk t lt → edt_oksk E L Fs Fk ts lts → edt_oksk E L Fs Fk (t +:: ts) (lt +:: lts).
```

**`edt_okf`** — the instance without known flags (`Fk = []`; `edt_ok E L := edt_okf E L []`) *(typing/elaborated_drop.v:511)*
```coq
Notation edt_okf E L Fs := (edt_okk E L Fs []).
```

**`elaborated_drop`** — the program of the drop of an owned local `p` along `t` (`edrop`) *(typing/elaborated_drop.v:1317)*
```coq
Definition elaborated_drop {𝔄} (t: edt 𝔄) (p: path) (kn ku: val) : expr :=
  edrop t (PEDeref (syn_kind 𝔄) None (PEVal p)) kn (Some (of_val ku)).
```

**`edrop`** — the drop of a place expression along a tree, with a normal continuation and an unwind continuation (`None`: cleanup mode, an unwind aborts) *(typing/elaborated_drop.v:140)*
```coq
Fixpoint edrop {𝔄} (t: edt 𝔄) (r: place_expr) (kn: expr) (ku: option expr) {struct t} : expr :=
  match t with
  | EDead => enorm (ejump kn)
  | EStatic _ f => edrop_call f r kn ku
  | @EOpenStruct L _ ts =>
      (fix go (𝔄lb: syn_typel) {𝔄la} (ts: hlist edt 𝔄la) (kn: expr) (ku: option expr) : expr :=
        match ts with
        | +[] => enorm (ejump kn)
        | @hcons _ _ 𝔅 𝔄la' t' ts' =>
            edrop t' (PEField (struct_goffset L false (𝔄lb ++ 𝔅 :: 𝔄la') PMThin (length 𝔄lb)) MKThin r)
              (ekont (go (lsnoc 𝔄lb 𝔅) ts' kn ku))
              ((λ u, ekont (go (lsnoc 𝔄lb 𝔅) ts' u None)) <$> ku)
        end) [] _ ts kn ku
  | @EOpenEnum EL 𝔄l ts =>
      (case: GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pe_addr r) of
        vec_to_list (plistc_to_vec
          ((fix go (j: nat) {𝔄la} (ts: hlist edt 𝔄la) : plistc expr 𝔄la :=
            match ts with
            | +[] => -[]
            | t' +:: ts' =>
                edrop t' (PEField (enum_offset EL 𝔄l j) MKThin (PEDowncast j r))
                  (ekont (enorm (ejump kn))) ((λ u, ekont (enorm (ejump u))) <$> ku) -:: go (S j) ts'
            end) 0%nat _ ts)))%E
  | @EVariant EL 𝔄l i t' =>
      edrop t' (PEField (enum_offset EL 𝔄l i) MKThin (PEDowncast i r))
        (ekont (enorm (ejump kn))) ((λ u, ekont (enorm (ejump u))) <$> ku)
  | @EOpenBox 𝔅 fb t' =>
      edrop t' (PEPtr 𝔅 r) (ekont (edrop_call fb r kn ku))
        ((λ u, ekont (edrop_call fb r u None)) <$> ku)
  | ECond f t' =>
      (* The read of the flag local [f] ([pctx_vexpr (PLocal 1 PHole) f], [wp_if_dflag]). *)
      (if: !ᶜ{syn_mty boolₛ} (pe_addr (PEAt f))
       then edrop t' r kn ku else ejump kn)%E
  end.
```

**`edrop_call`** — the call of a drop function at a droppable borrow, at a new local lifetime that ends after the call on both paths *(typing/elaborated_drop.v:128)*
```coq
Definition edrop_call (f: val) (r: place_expr) (kn: expr) (ku: option expr) : expr :=
  (Newlft;;
   let: "_eb" := &ᵘ (pe_ptr r) in
   let: "_ef" := f in
   call: "_ef" ["_eb"] → (ekont_ret (Endlft;; ejump kn))
     ⇝ (ekont (match ku with Some u => Endlft;; ejump u | None => Abort end)))%E.
```

**`type_elaborated_drop`** — the elaborated drop of `p ◁ₗown{n} lt` along a tree that lines up with `lt` ends with `p ◁ₗown{n} Moved (lty_fold lt)`, then `kn`, or (if the tree may unwind) `ku`; proved from typing rules only *(typing/elaborated_drop.v:1367)*
```coq
Lemma type_elaborated_drop {𝔄 𝔄l ℭ} `{!Sized 𝔄} E L Il ϝ' (C: cctx ℭ) p n
    (lt: lty 𝔄) (t: edt 𝔄) (T: tctx 𝔄l) (kn ku: val) trn tru :
  let I := InvCtx Il ϝ' AtomicClosed in
  let T' := λ _: vec val 0, p ◁ₗown{n} Moved (lty_fold lt) +:: T in
  Forall (lctx_lft_alive E L) L.*1.*1 →
  lctx_ictx_alive E L I →
  edt_ok E L t lt →
  kn ◁cont{L, I, T'} trn ∈ C →
  (edt_unwinds t → ku ◁cont{L, I, T'} tru ∈ C) →
  ⊢ typed_body E L I C
      (p ◁ₗown{n} lt +:: T)
      (elaborated_drop t p kn ku)
      (λ post '(_ -:: xl), λ mask π, ∀ y,
         trn post (y -:: xl) mask π ∧ (edt_unwinds t → tru post (y -:: xl) mask π))%type.
```

**`dflags`** — the linked drop flags `Fs`, of unknown values *(typing/elaborated_drop.v:524)*
```coq
Fixpoint dflags (Fs: list (val * dflag_id)) : tctx (replicate (length Fs) dflagₛ) :=
  match Fs return tctx (replicate (length Fs) dflagₛ) with
  | [] => +[]
  | (f, φ) :: Fs' => of_val f ◁ᵇ{φ, true} None +:: dflags Fs'
  end.
```

**`type_elaborated_drop_flags`** — the same with the linked flags `Fs` of the conditional drops in the context; the flags stay linked (`type_elaborated_drop` is the instance `Fs = []`) *(typing/elaborated_drop.v:1354)*
```coq
Lemma type_elaborated_drop_flags {𝔄 𝔄l ℭ} `{!Sized 𝔄} E L Il ϝ' (C: cctx ℭ) p n Fs
    (lt: lty 𝔄) (t: edt 𝔄) (T: tctx 𝔄l) (kn ku: val) trn tru :
  let I := InvCtx Il ϝ' AtomicClosed in
  let T' := λ _: vec val 0, p ◁ₗown{n} Moved (lty_fold lt) +:: dflags Fs h++ T in
  Forall (lctx_lft_alive E L) L.*1.*1 →
  lctx_ictx_alive E L I →
  edt_okf E L Fs t lt →
  kn ◁cont{L, I, T'} trn ∈ C →
  (edt_unwinds t → ku ◁cont{L, I, T'} tru ∈ C) →
  ⊢ typed_body E L I C
      (p ◁ₗown{n} lt +:: dflags Fs h++ T)
      (elaborated_drop t p kn ku)
      (λ post '(_ -:: xl), λ mask π, ∀ y,
         trn post (y -:: xl) mask π ∧ (edt_unwinds t → tru post (y -:: xl) mask π))%type.
```

**`kflags`** — the unlinked drop flags `Fk`, of known values (`f ◁ᵇ{φ} b`) *(typing/elaborated_drop.v:553)*
```coq
Fixpoint kflags (Fk: list (val * dflag_id * bool)) : tctx (replicate (length Fk) dflagₛ) :=
  match Fk return tctx (replicate (length Fk) dflagₛ) with
  | [] => +[]
  | (f, φ, b) :: Fk' => of_val f ◁ᵇ{φ} b +:: kflags Fk'
  end.
```

**`type_elaborated_drop_known`** — the same with the unlinked flags `Fk` of known values in the context, after the linked ones; the flags stay as they are (`type_elaborated_drop_flags` is the instance `Fk = []`) *(typing/elaborated_drop.v:1328)*
```coq
Lemma type_elaborated_drop_known {𝔄 𝔄l ℭ} `{!Sized 𝔄} E L Il ϝ' (C: cctx ℭ) p n Fs Fk
    (lt: lty 𝔄) (t: edt 𝔄) (T: tctx 𝔄l) (kn ku: val) trn tru :
  let I := InvCtx Il ϝ' AtomicClosed in
  let T' := λ _: vec val 0, p ◁ₗown{n} Moved (lty_fold lt) +:: dflags Fs h++ kflags Fk h++ T in
  Forall (lctx_lft_alive E L) L.*1.*1 →
  lctx_ictx_alive E L I →
  edt_okk E L Fs Fk t lt →
  kn ◁cont{L, I, T'} trn ∈ C →
  (edt_unwinds t → ku ◁cont{L, I, T'} tru ∈ C) →
  ⊢ typed_body E L I C
      (p ◁ₗown{n} lt +:: dflags Fs h++ kflags Fk h++ T)
      (elaborated_drop t p kn ku)
      (λ post '(_ -:: xl), λ mask π, ∀ y,
         trn post (y -:: xl) mask π ∧ (edt_unwinds t → tru post (y -:: xl) mask π))%type.
```

### Definitions used by the statements

Definitions that the statements above refer to, in full (the interface closure, `tools/interface/closure_check.py`).

**`Kfield`** — The context of a field (folded siblings) *(typing/place_proj.v:187)*
```coq
Notation Kfield Lay tyb tya :=
  (PField Lay (hmap (λ _ ty, OfTy ty) tyb) PHole (hmap (λ _ ty, OfTy ty) tya)).
```

**`Khead`** — The context of a head field of a struct with a slice tail (the tail a leaf) *(typing/place_proj.v:191)*
```coq
Notation Khead SL tyb tya te :=
  (GPField SL true (hmap (λ _ ty, OfTy ty) tyb) PHole
    (hmap (λ _ ty, OfTy ty) tya h++ +[OfTy (slice_ty te)])).
```

**`Kidx`** — The context of the element at the index `px` of a slice: the right part of the split at `px`, whose left part of length 1 is the element *(typing/place_proj_base.v:239)*
```coq
Notation Kidx ty px w K :=
  (PConcatR (SliceLty (OfTy ty)) (PConcatL (PElem w K) (SliceLty (OfTy ty)) (ConstLength 1)) px).
```

**`Kss`** — The context of the sub-array of `k` elements from `from` of an array of length `n`: the array as the slice place of its elements, split at `from` and at … *(typing/place_proj_base.v:251)*
```coq
Notation Kss n ty from k := (PAsSlice n ty (Ksub ty from k (sub_wit k) PHole)).
```

**`Ksub`** — The context of the sub-array of `k` elements from `from` of a slice: the left part of length `k` of the right part of the split at `from`, seen as an array *(typing/place_proj_base.v:244)*
```coq
Notation Ksub ty from k w K :=
  (PConcatR (SliceLty (OfTy ty)) (PConcatL (PAsArray k ty w K) (SliceLty (OfTy ty)) (ConstLength k))
    (ConstLength from)).
```

**`Ktail`** — The context of the tail of a struct with a slice tail (head fields as leaves) *(typing/place_proj.v:1356)*
```coq
Notation Ktail SL tyl := (GPField SL true (hmap (λ _ ty, OfTy ty) tyl) PHole +[]).
```

**`PField`** — The field step of a struct whose field is not at a fat position (`u = false`; see `design_docs/layout-meta-and-slices.md`, §13) *(typing/lpath.v:5942)*
```coq
Notation PField L lb K la := (GPField L false lb K la).
```

**`POwn`** — the step of a box (`GPOwn false`: its dereference is checked) *(typing/lpath.v:1124)*
```coq
Notation POwn n K := (GPOwn false n K).
```

**`PLocal`** — the step of the allocation of a local (`GPOwn true`: MiniRust's `Local`, not checked) *(typing/lpath.v:1125)*
```coq
Notation PLocal n K := (GPOwn true n K).
```

**`PctxUExcl`** — the class form of `pctx_uexcl` *(typing/lpath.v:5892)*
```coq
Class PctxUExcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_uexcl_holds : pctx_uexcl K.
```

**`bor_kind`** — the borrow kinds of places *(typing/ltype.v:146)*
```coq
Inductive bor_kind :=
| Owned (m: nat)
| Uniq (κ: lft) (ξi: positive).
```

**`dflag_id`** — The name of a drop flag (`design_docs/maybe-moved.md` §2): a ghost name, bound by `typed_body_dflag_new` (`typing/drop_flag.v`) *(typing/ltype.v:394)*
```coq
Notation dflag_id := gname.
```

**`dflag_set`** — The value of the flag after the constant `b` has been written into it (`type_write_place_nocell_instr` at the pointee of the local) *(typing/drop_flag.v:36)*
```coq
Definition dflag_set (x: ~~ dflagₛ) (b: bool) : ~~ dflagₛ :=
  (pctx_bset (POwn 1 (PHole (𝔅:=boolₛ))) (pctx_set (POwn 1 (PHole (𝔅:=boolₛ))) x.1 b) 0 (syn_cfbytes (𝔄:=boolₛ) b), x.2).
```

**`dflag_tok`** — Drop flags  The token of the drop flag named `φ` at the value `b` (true: initialized), of fraction `q` (`typing/drop_flag.v`): a maybe-moved leaf … *(typing/ltype.v:3535)*
```coq
Definition dflag_tok (φ: dflag_id) (q: Qp) (b: bool) : iProp Σ :=
  own φ (to_dfrac_agree (DfracOwn q) (Nat.b2n b : leibnizO nat)).
```

**`dflag_val`** — The value of the flag *(typing/drop_flag.v:32)*
```coq
Definition dflag_val (x: ~~ dflagₛ) : bool := x.1.2.
```

**`dflagₛ`** — The refinement of a flag element: that of the bool local *(typing/drop_flag.v:25)*
```coq
Notation dflagₛ := (oplaceₛ boolₛ).
```

**`edt_ok`** — Without drop flags *(typing/elaborated_drop.v:515)*
```coq
Notation edt_ok E L := (edt_okf E L []).
```

**`ejump`** — A jump without arguments *(typing/elaborated_drop.v:121)*
```coq
Definition ejump (k: expr) : expr := (jump: k [])%E.
```

**`ekont`** — A continuation without arguments, and a return continuation (its argument is ignored): the closures of closed bodies *(typing/elaborated_drop.v:118)*
```coq
Definition ekont (e: expr) : expr := Rec BAnon [] e.
```

**`ekont_ret`** — the return continuation of a drop elaboration *(typing/elaborated_drop.v:119)*
```coq
Definition ekont_ret (e: expr) : expr := Rec BAnon [BAnon] e.
```

**`enorm`** — Forgetting a node whose parts are moved-out (`type_forget_place_instr`), then `e` *(typing/elaborated_drop.v:123)*
```coq
Definition enorm (e: expr) : expr := ((Skip;; Skip);; e)%E.
```

**`fcode`** — The selector of field `j` of a struct: `false :: replicate j true` *(typing/lpath.v:125)*
```coq
Definition fcode (j: nat) : lpath := false :: replicate j true.
```

**`hnilb`** — The list is empty *(typing/ltype.v:6280)*
```coq
Definition hnilb {F: syn_type → Type} {Xl} (xl: hlist F Xl) : bool :=
  match xl with +[] => true | _ => false end.
```

**`lpat`** — The `Σ`-independent part of a place type: which subplaces are blocked, and at which lifetime *(typing/lstate.v:864)*
```coq
Inductive lpat :=
| PatLeaf
| PatUniqBlocked (α: lft)
| PatUniq (p: lpat)
| PatOwn (p: lpat)
(* A struct, with the patterns of its fields, see [GStructLty] in [typing/ltype.v]. The array
   and slice nodes use it too. *)
| PatStruct (ps: list lpat)
(* A shared-blocked place: shared at [α] (its value does not change), with the pattern [p]
   of its contents, see [ShrBlocked] in [typing/ltype.v]. *)
| PatShrBlocked (α: lft) (p: lpat)
(* A sum at a fixed variant, see [SumLty] in [typing/ltype.v]. *)
| PatSum (p: lpat)
(* An opened subplace ([OpenedLty] in [typing/ltype.v],
   [design_docs/opened-lty-nested-plan.md]): the open tokens of the keys [κl] (of
   [typing/lft_count.v]) keep [κo] alive; [p] is the pattern of the contents. *)
| PatOpened (κo: lft) (κl: list (lft * list lft)) (p: lpat).
```

**`lsnoc`** — The list `𝔄l` with `𝔄` at its end (the fields before the next one) *(typing/elaborated_drop.v:136)*
```coq
Definition lsnoc (𝔄l: syn_typel) (𝔄: syn_type) : syn_typel := 𝔄l ++ [𝔄].
```

**`lty_bknode`** — The places whose byte state is observable (`ltype_bown_obs`: related to the denotation of their refinement by `pbrel`) at a position of kind `k`: the … *(typing/ltype.v:6352)*
```coq
Definition lty_bknode (k: ukind) {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | Moved _ | DropBlocked _ _ | OfRes _ => match k with UNone | UIn | URoot => True | _ => False end
  | @ResUniqLty _ _ 𝔅 _ _ =>
      match k with UNone => True | UIn | URoot => syn_sized 𝔅 | _ => False end
  | _ => lty_uknode k lt
  end.
```

**`lty_esized`** — The elements of a slice place are sized *(typing/ltype.v:6289)*
```coq
Definition lty_esized {𝔄} (lt: lty 𝔄) : Prop :=
  match 𝔄 with sliceₛ 𝔅 => syn_sized 𝔅 | _ => False end.
```

**`lty_feq`** — The parts of the split slices of `lt` have the same folded type, and the slice place of an array folds to the slice of its element type (the condition of … *(typing/ltype.v:970)*
```coq
Fixpoint lty_feq {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | OwnPtrLty _ lt | SumLty _ _ _ lt | SliceLty lt | ArrayLty _ lt => lty_feq lt
  | UnionLty _ _ lts =>
      foldr and True (hcmap (λ _ ol, match ol with Some lt => lty_feq lt | None => True end) lts)
  | GStructLty _ _ lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
      match lts with +[] => True | lt +:: lts' => lty_feq lt ∧ go lts' end) _ lts
  | ConcatLty lt1 lt2 _ | SliceAtLty lt1 _ lt2 => lty_feq lt1 ∧ lty_feq lt2 ∧ lty_fold lt1 = lty_fold lt2
  | AsSliceLty _ ty lt => lty_feq lt ∧ lty_fold lt = slice_ty ty
  | AsArrayLty k ty _ lt => lty_feq lt ∧ lty_fold lt = array_ty k ty
  | _ => True
  end.
```

**`lty_is_cpd`** — the place type is a compound node *(typing/ltype.v:6218)*
```coq
Definition lty_is_cpd {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | GStructLty _ _ _ | OwnPtrLty _ _ | UniqLty _ _ | SumLty _ _ _ _
  | SliceLty _ | ArrayLty _ _ | ConcatLty _ _ _ | AsSliceLty _ _ _
  | OpenedLty _ _ _ _ | AsArrayLty _ _ _ _ | UnionLty _ _ _ | SumAnyLty _ _ | SliceAtLty _ _ _ => True
  (* A shared-blocked compound place (the whole referent of a unique borrow shared in the
     body of the borrow). *)
  | ShrBlocked lt' _ => lty_ofty lt' = false
  | _ => False
  end.
```

**`lty_no_open`** — No opened nodes, at any pattern (the components of `SumAnyLty`) *(typing/ltype.v:620)*
```coq
Definition lty_no_open {𝔄} (lt: lty 𝔄) : Prop := ∀ p, lty_otoks lt p = [].
```

**`lty_ofty`** — An unblocked leaf `OfTy ty` (the contents of a shared-blocked leaf) *(typing/ltype.v:726)*
```coq
Definition lty_ofty {𝔄} (lt: lty 𝔄) : bool := if lt is OfTy _ then true else false.
```

**`lty_shrin`** — the place type can be shared as a whole (`lty_shrinb` at `false`) *(typing/lty_wf.v:894)*
```coq
Notation lty_shrin := (lty_shrinb false).
```

**`lty_sized`** — The type of a place is sized *(typing/pctx_acc.v:64)*
```coq
Definition lty_sized {𝔄} (lt: lty 𝔄) : bool := syn_sized 𝔄.
```

**`lty_sshapeb`** — The slice place types (`lty_sshape` of `typing/lpath.v`), as a boolean *(typing/ltype.v:759)*
```coq
Fixpoint lty_sshapeb {𝔄} (lt: lty 𝔄) : bool :=
  match lt with
  | SliceLty _ | ArrayLty _ _ | SliceAtLty _ _ _ => true
  | AsArrayLty k _ _ _ => bool_decide (0 < k)
  | ConcatLty lt1 lt2 _ => lty_sshapeb lt1 && lty_sshapeb lt2
  | _ => false
  end.
```

**`lty_uleaf`** — The leaf referents of unique borrows that can be shared with the borrow: unblocked, or shared-blocked (`shr_blocked_uniq`: its observer gives the guard of … *(typing/lty_wf.v:183)*
```coq
Definition lty_uleaf {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with OfTy _ => True | ShrBlocked lt' _ => lty_ofty lt' = true | _ => False end.
```

**`lty_ushrin`** — the place type can be shared as a whole below a unique borrow (`lty_shrinb` at `true`) *(typing/lty_wf.v:895)*
```coq
Notation lty_ushrin := (lty_shrinb true).
```

**`lty_vcl`** — The compound places whose view gives their shared view at their value (`lty_vcleaf` of `typing/place_res_ops.v`, with `lty_shrinb false`): structs without a … *(typing/lty_wf.v:191)*
```coq
Fixpoint lty_vcl {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | OfTy _ => True
  | ShrBlocked lt' _ => lty_vcl lt'
  | GStructLty _ u lts => u = false ∧
      (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_vcl lt' ∧ go lts'
        end) _ lts
  | @OwnPtrLty _ _ 𝔅 _ lt' => syn_sized 𝔅 ∧ lty_vcl lt'
  | SumLty _ _ _ lt' => lty_vcl lt'
  | UnionLty _ _ lts => foldr and True (hcmap (λ 𝔅 ol, match ol with
      | Some lt' => lty_vknown lt' ∧ lty_vcl lt'
      | None => True end) lts)
  | _ => False
  end.
```

**`lty_vknown`** — Whether the bytes of a place outside its exclusive bytes are tied to its byte tree in its view: for the sized leaves and shared-blocked places, the boxes, … *(typing/ltype.v:2562)*
```coq
Fixpoint lty_vknown {𝔄} (lt: lty 𝔄) : bool :=
  match lt with
  | @OfTy _ _ 𝔅 _ | @UniqBlocked _ _ 𝔅 _ _ | @ShrBlocked _ _ 𝔅 _ _ =>
      syn_sized 𝔅
  | OwnPtrLty _ _ => true
  | @GStructLty _ _ 𝔅l L u lts =>
      syn_sized (gstructₛ L u 𝔅l) &&
        foldr andb true (hcmap (λ 𝔅 lt, syn_sized 𝔅 && lty_vknown lt) lts)
  | UnionLty _ _ lts => foldr andb true
      (hcmap (λ _ ol, match ol with Some lt => lty_vknown lt | None => true end) lts)
  | @ArrayLty _ _ 𝔅 _ lt' => syn_sized 𝔅 && lty_vknown lt'
  | ConcatLty l r px =>
      (negb (px_end px) || bool_decide (lty_excl r = [])) && lty_vknown l && lty_vknown r
  | AsSliceLty _ _ lt' => lty_vknown lt'
  | _ => false
  end.
```

**`lty_wknode`** — The node at a position: foldable for the lenders (`lty_uknode`), but a moved-out or a resolved leaf in the contents of an opened node, which is only … *(typing/lty_wf.v:123)*
```coq
Definition lty_wknode (s: wpos) {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | Moved _ | DropBlocked _ _ | OfRes _ => if wp_op s then lty_bknode (wp_uk s) lt else lty_uknode (wp_uk s) lt
  (* A split at [EndLength] only where the program has the metadata of the split slice; a
     split at a path only with a closed path. *)
  | ConcatLty _ _ px =>
      lty_uknode (wp_uk s) lt ∧ (px_end px = true → wp_meta s = true) ∧ px_closed px
  (* The focused element of a slice place: at a closed path, not at [EndLength], where the
     program has the metadata of the slice (its index is checked against the length,
     [PEIndex]). *)
  | SliceAtLty _ px _ => lty_uknode (wp_uk s) lt ∧ px_end px = false ∧ px_closed px ∧ wp_meta s = true
  | _ => lty_uknode (wp_uk s) lt
  end.
```

**`ltype_obown`** — the ownership of a place type with no blocked bytes *(typing/ltype.v:3981)*
```coq
Notation ltype_obown := …
```

**`ltys_lsshapeb`** — The last field of a struct is a slice place type *(typing/ltype.v:768)*
```coq
Fixpoint ltys_lsshapeb {𝔅l} (lts: hlist lty 𝔅l) : bool :=
  match lts with
  | +[] => false
  | lt +:: lts' => match lts' with +[] => lty_sshapeb lt | _ => ltys_lsshapeb lts' end
  end.
```

**`pat_okeys`** — The lifetimes kept alive by the opened nodes of a pattern (`PatOpened κo _ _`), also behind unique borrows (as `pat_blk_lfts`) *(typing/ltype.v:537)*
```coq
Fixpoint pat_okeys (p: lpat) : list lft :=
  match p with
  | PatUniq p' | PatOwn p' | PatSum p' => pat_okeys p'
  | PatStruct ps =>
      (fix go ps := match ps with [] => [] | p :: ps => pat_okeys p ++ go ps end) ps
  | PatOpened κo _ p' => κo :: pat_okeys p'
  | _ => []
  end.
```

**`pctx_dlev`** — The number of owned pointers and unique borrows on the path (the depth decreases by at least one at each) *(typing/pctx_acc.v:359)*
```coq
Fixpoint pctx_dlev {𝔅 𝔄} (K: pctx 𝔅 𝔄) : nat :=
  match K with
  | PHole => 0
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_dlev K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K => pctx_dlev K
  | GPOwn _ _ K | PUniq _ K | PShr _ K | PResUniq _ K => S (pctx_dlev K)
  end.
```

**`pctx_root`** — Changing the type of the hole  `pctx_retype K 𝔅'` is the context `K` with a hole of type `𝔅'` (the same siblings and owned pointers), a context for the root … *(typing/lpath.v:5340)*
```coq
Fixpoint pctx_root {𝔅 𝔄} (K: pctx 𝔅 𝔄) (𝔅': syn_type) : syn_type :=
  match K with
  | PHole => 𝔅'
  | @GPField _ 𝔄lb _ 𝔄la L u _ K _ => gstructₛ L u (𝔄lb ++ pctx_root K 𝔅' :: 𝔄la)
  | GPOwn _ _ K => boxₛ (pctx_root K 𝔅')
  (* Not supported: changing the type of the payload of a sum, or of the elements of a
     slice (the layer is dropped, see [pctx_no_sum]). *)
  | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K
  | POpened _ _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K =>
      pctx_root K 𝔅'
  | PUniq _ K => uniq_borₛ (pctx_root K 𝔅')
  | PShr _ K => at_thin_ptrₛ (pctx_root K 𝔅')
  | PResUniq _ K => uniq_borₛ (pctx_root K 𝔅')
  end.
```

**`pctx_swf`** — The steps of slice places of `K` are well-formed: the part of a split slice, or the slice place of an array, that contains the hole is itself split, or a … *(typing/lpath.v:1253)*
```coq
Fixpoint pctx_swf {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
  match K with
  | PHole => True
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUniq _ K | PShr _ K | PResUniq _ K
  | PElem _ K | POpened _ _ _ K | PUnionF _ _ _ _ _ K | PSliceAt _ _ _ K => pctx_swf K
  | PConcatL K r _ => pctx_sstep K ∧ lty_pshape r ∧ pctx_swf K
  | PConcatR l K _ => lty_pshape l ∧ pctx_sstep K ∧ pctx_swf K
  | PAsSlice _ _ K => pctx_sstep K ∧ pctx_swf K
  | PAsArray _ _ _ K => pctx_swf K
  end.
```

**`pctx_uexcl`** — Exclusive union fields  Every field step `PUnionF` of `K` between the hole and the nearest pointer step above it has no valid siblings (`unosibs`): a change … *(typing/lpath.v:5884)*
```coq
Fixpoint pctx_uexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | PUnionF _ _ os i _ K => (pctx_hasptr K || unosibs os i) && pctx_uexcl K
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUniq _ K | PShr _ K | PResUniq _ K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_uexcl K
  end.
```

**`pctx_ulfts`** — The lifetimes of the enclosing unique borrows, outermost first *(typing/pctx_acc.v:252)*
```coq
Fixpoint pctx_ulfts {𝔅 𝔄} (K: pctx 𝔅 𝔄) : list lft :=
  match K with
  | PHole => []
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PShr _ K | PResUniq _ K => pctx_ulfts K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K => pctx_ulfts K
  | PUniq κ K => κ :: pctx_ulfts K
  end.
```

**`pctx_vlft`** — The lifetime of the view of the hole at the first shared reference or resolved unique borrow on the path, if any *(typing/pctx_acc.v:302)*
```coq
Fixpoint pctx_vlft {𝔅 𝔄} (K: pctx 𝔅 𝔄) : option lft :=
  match K with
  | PHole => None
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K => pctx_vlft K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K => pctx_vlft K
  | PShr κ K | PResUniq κ K => Some (pctx_slft K κ)
  end.
```

**`prfn`** — A refinement is either a place refinement (for a leaf, or a folded compound place) or a structured refinement (for an unfolded compound place) *(typing/lstate.v:257)*
```coq
Definition prfn (𝔄: syn_type) : Type := (place_rfn 𝔄 + prfn_struct 𝔄)%type.
```

**`prfn_rsv`** — the prophecy variables reserved by a refinement *(typing/lstate.v:631)*
```coq
Fixpoint prfn_rsv {𝔄} : prfn 𝔄 → list proph_var → Prop :=
  match 𝔄 return prfn 𝔄 → list proph_var → Prop with
  | uniq_borₛ 𝔅 => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr (_, r', ξi) => prfn_rsv r' ζl ∧
          (λ π, (π (uniq_prvar (prfn_wit r') ξi)).1) ./ ζl
      end
  | boxₛ 𝔅 => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr (_, _, r') => prfn_rsv r' ζl
      end
  | enumₛ _ 𝔅l => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr s => psum_all (λ _ r', prfn_rsv r' ζl) s
      end
  | unionₛ _ 𝔅l => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr s =>
          (fix go (𝔅l: list syn_type) : plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → Prop :=
             match 𝔅l return plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → Prop with
             | [] => λ _, True
             | 𝔅 :: 𝔅l' => λ rs,
                 match phd rs with Some r' => prfn_rsv r' ζl | None => True end ∧ go 𝔅l' (ptl rs)
             end) 𝔅l s.2
      end
  | gstructₛ _ _ 𝔅l => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr rs =>
          (fix go (𝔅l: list syn_type) : plist (λ 𝔅, prfn 𝔅) 𝔅l → Prop :=
             match 𝔅l return plist (λ 𝔅, prfn 𝔅) 𝔅l → Prop with
             | [] => λ _, True
             | 𝔅 :: 𝔅l' => λ rs, prfn_rsv (phd rs) ζl ∧ go 𝔅l' (ptl rs)
             end) 𝔅l rs
      end
  | sliceₛ 𝔅 => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr es => Forall (λ r', prfn_rsv r' ζl) es
      end
  | _ => λ r ζl, match r with inl lr => place_rfn_rsv lr ζl | inr e => match e with end end
  end.
```

**`psum_proj`** — The payload of a sum, if it is of variant `i` *(typing/lstate.v:28)*
```coq
Fixpoint psum_proj {Xl: list A} : ∀ i, psum F Xl → option (F (Xl !!ₗ i)) :=
  match Xl with
  | [] => fin_0_inv _
  | X :: Xl' => fin_S_inv (λ i, psum F (X :: Xl') → option (F ((X :: Xl') !!ₗ i)))
      (λ s, match s with inl a => Some a | inr _ => None end)
      (λ j s, match s with inl _ => None | inr s' => psum_proj j s' end)
  end.
```

**`psum_proj_or`** — the payload of a sum value at a variant, or the witness `w` *(typing/lstate.v:48)*
```coq
Definition psum_proj_or {Xl: list A} i (s: psum F Xl) (w: F (Xl !!ₗ i)) : F (Xl !!ₗ i) :=
  match psum_proj i s with Some y => y | None => w end.
```

**`sumany_tyl`** — The folded types of the components *(typing/place_sum_any.v:33)*
```coq
Notation sumany_tyl lts := (hmap (λ _ lt, lty_fold lt) lts).
```

**`syn_sbytes`** — The bytes `fb` that a typed store of the value `x` writes: fancy bytes of `x` at its MiniRust type, the canonical ones (`syn_cfbytes`) if its fancy value … *(typing/value_ctx.v:50)*
```coq
Definition syn_sbytes {𝔄} (x: ~~𝔄) (fb: list fbyte) : Prop :=
  syn_vfbytes_ok x fb ∧ ∀ fv, syn_fval x = Some fv → fv_cells fv = [] → fb = syn_cfbytes x.
```

**`syn_vbsize`** — The size of a value: the static size of its type, or (for a slice) the size of its elements *(typing/lstate.v:164)*
```coq
Definition syn_vbsize {𝔄} : ~~𝔄 → nat :=
  match 𝔄 return ~~𝔄 → nat with
  | sliceₛ 𝔅 => λ xs: list (~~𝔅), (length xs * syn_bsize 𝔅)%nat
  | gstructₛ L u 𝔄l => λ x,
      if u then mty_size (@syn_vmty (gstructₛ L u 𝔄l) x) else syn_bsize (gstructₛ L u 𝔄l)
  | pcellₛ lm => λ x, mty_size (@syn_vmty (pcellₛ lm) x)
  | uninit_lmₛ lm => λ x, mty_size (@syn_vmty (uninit_lmₛ lm) x)
  | dynₛ 𝔐 => λ x, mty_size (@syn_vmty (dynₛ 𝔐) x)
  | 𝔄' => λ _, syn_bsize 𝔄'
  end.
```

**`uftys`** — The field types of a folded union: `fos +!! j` where it is `Some`, else `tyl +!! j` *(typing/ltype.v:397)*
```coq
Definition uftys `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) (fos: hlist (λ 𝔄, option (type 𝔄)) 𝔄l)
    : typel 𝔄l :=
  hzip_with (λ _ o ty, default ty o) fos (hlist_to_plist tyl).
```

**`uk_field`** — the unique-borrow kind of a field position *(typing/ltype.v:6295)*
```coq
Definition uk_field (k: ukind) (u last: bool) : ukind :=
  match k with UNone => UNone | URoot => if u && last then UTail else UIn | _ => UIn end.
```

**`uk_in`** — the unique-borrow kind inside a node *(typing/ltype.v:6292)*
```coq
Definition uk_in (k: ukind) : ukind := if k is UNone then UNone else UIn.
```

**`uk_own`** — The pointee of an owned pointer is at a fat position (`own_node`) *(typing/ltype.v:6294)*
```coq
Definition uk_own (k: ukind) : ukind := if k is UNone then UNone else URoot.
```

**`uk_slice`** — the unique-borrow kind of a slice part *(typing/ltype.v:6297)*
```coq
Definition uk_slice (k: ukind) : ukind := if k is UNone then UNone else UESl.
```

**`uniq_bor_set_current`** — a unique borrow value with its current value replaced *(typing/lpath.v:841)*
```coq
Definition uniq_bor_set_current {𝔄} (m: ~~ (uniq_borₛ 𝔄)) (y: ~~𝔄) : ~~ (uniq_borₛ 𝔄) :=
  match m with (l, _, ξi, d, g, idx) => (l, y, ξi, d, g, idx) end.
```

**`uofty`** — The children of the valid folded fields `os` of an unfolded union (`PUnionF`) *(typing/lpath.v:890)*
```coq
Definition uofty {𝔄l} (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) : hlist (λ 𝔄, option (lty 𝔄)) 𝔄l :=
  hmap (λ _ o, match o with Some ty => Some (OfTy ty) | None => None end) os.
```

**`upat_p`** — The pattern of a `plist` of options: which entries are `Some` *(typing/lstate.v:727)*
```coq
Fixpoint upat_p {A} {F: A → Type} {Xl: list A} : plist (λ X, option (F X)) Xl → list bool :=
  match Xl with [] => λ _, [] | _ :: _ => λ '(o -:: xl'), bool_decide (is_Some o) :: upat_p xl' end.
```

**`usel`** — The fields of `tyl` valid in `vm`, as folded types *(typing/place_union_node.v:171)*
```coq
Fixpoint usel {𝔄l} (tyl: typel 𝔄l) (vm: list bool) : hlist (λ 𝔄, option (type 𝔄)) 𝔄l :=
  match tyl in hlist _ 𝔄l return hlist (λ 𝔄, option (type 𝔄)) 𝔄l with
  | +[] => +[]
  | ty +:: tyl' => (if default false (head vm) then Some ty else None) +:: usel tyl' (tail vm)
  end.
```

**`vplace_own`** — The place type is well-formed (`lty_wf`, `typing/lty_wf.v`): every rule may assume it of its input places, and re-establishes it for its output places *(typing/vplace.v:68)*
```coq
Definition vplace_own {𝔄} (lt: lty 𝔄) (x: ~~ (vplaceₛ 𝔄)) (tid: thread_id) (v: val) : iProp Σ := …
```

**`wpos_child`** — the position of a child of a node *(typing/lty_wf.v:54)*
```coq
Definition wpos_child (s: wpos) (k: ukind) : wpos :=
  WPos false (wp_view s) false false k (wp_op s) false.
```

**`wpos_field`** — the position of a field (`u`: at a fat position, `b`: the last field) *(typing/lty_wf.v:74)*
```coq
Definition wpos_field (s: wpos) (u b: bool) : wpos :=
  WPos false (wp_view s) false false (uk_field (wp_uk s) u b) (wp_op s) (u && b && wp_meta s).
```

**`wpos_open`** — the position of an opened node *(typing/lty_wf.v:65)*
```coq
Definition wpos_open (s: wpos) : wpos :=
  WPos (wp_root s) (wp_view s) false false (wp_uk s) true (wp_meta s).
```

**`wpos_own`** — The pointee of a box, and a field of a struct (`u`: with an unsized tail; `b`: the last field) *(typing/lty_wf.v:72)*
```coq
Definition wpos_own (s: wpos) : wpos :=
  WPos false (wp_view s) false false (uk_own (wp_uk s)) (wp_op s) true.
```

**`wpos_res`** — The referent of a resolved unique borrow: its views are evaluated from the address of the referent, so the place has no split at `EndLength` there (`wp_meta`) *(typing/lty_wf.v:60)*
```coq
Definition wpos_res (s: wpos) : wpos :=
  WPos false (wp_view s) false true (uk_uniq (wp_view s)) false true.
```

**`wpos_shr`** — the position of the referent of a shared reference *(typing/lty_wf.v:58)*
```coq
Definition wpos_shr : wpos := WPos false true false false UNone false true.
```

**`wpos_slice`** — the position of the slice place of an array *(typing/lty_wf.v:56)*
```coq
Definition wpos_slice (s: wpos) : wpos :=
  WPos false (wp_view s) (negb (wp_view s)) false (uk_slice (wp_uk s)) (wp_op s) (wp_meta s).
```

**`wpos_top`** — the position of the root of a place *(typing/lty_wf.v:48)*
```coq
Definition wpos_top : wpos := WPos true false false false UNone false false.
```

**`wpos_uniq`** — The referent of a unique borrow, and the contents of an opened node (at its position) *(typing/lty_wf.v:63)*
```coq
Definition wpos_uniq (s: wpos) : wpos :=
  WPos false (wp_view s) false false (uk_uniq (wp_view s)) false true.
```

**`lty_otoks`** — The keys of the opened nodes of `lt` at the pattern `p`, with the lifetimes they keep alive: the pattern is followed as by the interpretation in `Owned` … *(typing/ltype.v:599)*
```coq
Fixpoint lty_otoks {𝔄} (lt: lty 𝔄) (p: lpat) {struct lt} : list (lft * list lkey) :=
  match lt with
  | UniqLty lt' _ => lty_otoks lt' (pat_uniq p)
  | OwnPtrLty _ lt' => lty_otoks lt' (pat_own p)
  | GStructLty _ _ lts =>
      concat (imap (λ j f, f (pat_nth p j)) (hcmap (λ _ lt, lty_otoks lt) lts))
  | SumLty _ _ _ lt' => lty_otoks lt' (pat_sum p)
  | UnionLty _ _ lts =>
      concat (imap (λ j f, f (pat_nth (pat_sum p) j))
        (hcmap (λ _ ol, match ol with Some lt => lty_otoks lt | None => λ _, [] end) lts))
  | ArrayLty n lt' => concat ((λ j, lty_otoks lt' (pat_nth p j)) <$> seq 0 n)
  | ConcatLty lt1 lt2 _ => lty_otoks lt1 (pat_nth p 0) ++ lty_otoks lt2 (pat_nth p 1)
  | AsSliceLty _ _ lt' | AsArrayLty _ _ _ lt' => lty_otoks lt' (pat_nth p 0)
  (* The focused element only: the other elements have no opened nodes ([lty_colok]). *)
  | SliceAtLty _ _ lt_x => lty_otoks lt_x (pat_nth p 1)
  | OpenedLty lt' _ _ _ =>
      match p with PatOpened κo κl p' => (κo, κl) :: lty_otoks lt' p' | _ => [] end
  | _ => []
  end.
```

**`lty_pshape`** — The parts of a split slice (`ltype_own_ogcp`): slice place types or leaf parts (refined by their current values, `prfn_list`), an unblocked leaf, or a … *(typing/lpath.v:545)*
```coq
Definition lty_pshape {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | OfTy _ => True
  | ShrBlocked lt' _ => lty_ofty lt' = true ∨ lty_sshape lt'
  | _ => lty_sshape lt
  end.
```

**`lty_uniq_bor_ok`** — the place type admits a unique borrow at its leaves (by the kind of the position) *(typing/ltype.v:6393)*
```coq
with lty_uniq_bor_ok (k: ukind) {𝔄} (lt: lty 𝔄) {struct lt} : Prop :=
  lty_bknode k lt ∧
  match lt with
  | OfTy _ | UniqBlocked _ _ | OfRes _ | Moved _ | DropBlocked _ _ | ShrLty _ _ | ResUniqLty _ _
  | MaybeMoved _ _ => True
  | ShrBlocked lt' _ => lty_uniq_bor_ok (if lty_ushapeb lt' then k else uk_in k) lt'
  | UniqLty lt' _ => lty_uok URoot lt'
  | OwnPtrLty _ lt' => lty_uniq_bor_ok (uk_own k) lt'
  | SumLty _ _ _ lt' => lty_uniq_bor_ok (uk_in k) lt'
  | GStructLty _ u lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
      match lts with
      | +[] => True
      | lt' +:: lts' => lty_uniq_bor_ok (uk_field k u (hnilb lts')) lt' ∧ go lts'
      end) _ lts
  | SliceLty lt' | ArrayLty _ lt' => lty_uniq_bor_ok (uk_in k) lt'
  | SliceAtLty lt' _ lt_x => lty_uniq_bor_ok (uk_in k) lt' ∧ lty_uniq_bor_ok (uk_in k) lt_x
  | ConcatLty l r _ => lty_uniq_bor_ok (uk_slice k) l ∧ lty_uniq_bor_ok (uk_slice k) r
  | AsSliceLty _ _ lt' => lty_uniq_bor_ok (uk_slice k) lt'
  | AsArrayLty _ _ _ lt' => lty_uniq_bor_ok (uk_in k) lt'
  | UnionLty _ _ lts => foldr and True
      (hcmap (λ _ ol, match ol with Some lt => lty_uniq_bor_ok (uk_in k) lt | None => True end) lts)
  | OpenedLty lt' _ _ _ => lty_uniq_bor_ok k lt'
  | SumAnyLty _ lts => foldr and True (hcmap (λ _ lt, lty_uniq_bor_ok (uk_in k) lt) lts)
  end.
```

**`ltype_obownb`** — The byte-indexed interpretation in `Owned` mode (`typing/ltype.v`): the nodes of `cpd_own` are at it *(typing/ltype.v:3922)*
```coq
with ltype_obownb (bk: bkend) (o c v iv: bool) {𝔄} (lt: lty 𝔄) {struct lt} :
    nat → lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ := …
```

**`bkend`** — the ghost names of the byte back-end of a place (`typing/bytes_backend.v`) *(typing/bytes_backend.v:34)*
```coq
Definition bkend := list gname.
```

**`btree`** — the byte state of a region (up to the next pointer): its bytes and the marks of its reserved leaves *(typing/lstate.v:940)*
```coq
Record btree := BT { bt_bytes : list fbyte; bt_rmk : list (option fbyte) }.
```

**`oplaceₛ`** — The value of a place element rooted at an owned location: a box value (whose bytes are those of when the box was unfolded, `design_docs/box-bytes.md`, §4.1) … *(typing/vplace.v:40)*
```coq
Notation oplaceₛ 𝔄 := (vplaceₛ (boxₛ 𝔄)).
```

**`pctx_hasptr`** — A pointer step *(typing/lpath.v:4209)*
```coq
Fixpoint pctx_hasptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => false
  | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => true
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_hasptr K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_hasptr K
  end.
```

**`place_rfn`** — the refinement of a place: a value or a prophetic future *(typing/lstate.v:156)*
```coq
Inductive place_rfn (𝔄: syn_type) : Type :=
| PlaceIn (x: ~~𝔄)
| PlaceProph (x₀: ~~𝔄) (f: proph 𝔄) (fb: proph (list fbyte)).
```

**`place_rfn_rsv`** — the prophecy variables reserved by the refinement of a place *(typing/lstate.v:628)*
```coq
Definition place_rfn_rsv {𝔄} (r: place_rfn 𝔄) (ζl: list proph_var) : Prop :=
  match r with PlaceIn _ => True | PlaceProph _ f fb => f ./ ζl ∧ fb ./ ζl end.
```

**`prfn_struct`** — Structured refinements of compound places *(typing/lstate.v:236)*
```coq
Fixpoint prfn_struct (𝔄: syn_type) : Type :=
  match 𝔄 with
  | uniq_borₛ 𝔅 => thin_ptr * (place_rfn 𝔅 + prfn_struct 𝔅) * positive
  (* A box: the location and the fancy bytes of the pointee when the box was unfolded (they are
     not updated by the writes below the box, [design_docs/box-bytes.md], §4.1), and the
     refinement of the pointee. *)
  | boxₛ 𝔅 => thin_ptr * list fbyte * (place_rfn 𝔅 + prfn_struct 𝔅)
  (* A sum at a fixed variant: the refinement of the payload. *)
  | enumₛ _ 𝔅l => psum (λ 𝔅, place_rfn 𝔅 + prfn_struct 𝔅) 𝔅l
  (* An unfolded union ([design_docs/union-places.md], §2.2): its chunks, and one optional
     refinement per field ([None] for an invalid field). *)
  | unionₛ _ 𝔅l => list (list fbyte) * plist (λ 𝔅, option (place_rfn 𝔅 + prfn_struct 𝔅)) 𝔅l
  (* A struct: the refinements of the fields. *)
  | gstructₛ _ _ 𝔅l => plist (λ 𝔅, place_rfn 𝔅 + prfn_struct 𝔅) 𝔅l
  (* A slice: the refinements of its elements (their number is the length of the slice). *)
  | sliceₛ 𝔅 => list (place_rfn 𝔅 + prfn_struct 𝔅)
  | _ => Empty_set
  end%type.
```

**`prfn_wit`** — A witness value (only used for inhabitation of prophecy variables) *(typing/lstate.v:271)*
```coq
Fixpoint prfn_wit {𝔄} : prfn 𝔄 → ~~𝔄 :=
  match 𝔄 return prfn 𝔄 → ~~𝔄 with
  | uniq_borₛ 𝔅 => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr (l', r', ξi) => (l', prfn_wit r', ξi, 0%nat, 0%nat, idx_dummy)
      end
  | boxₛ 𝔅 => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr (l', bs, r') => ((l', bs), prfn_wit r')
      end
  | enumₛ _ 𝔅l => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr s => psum_map1 (λ _ r', prfn_wit r') s
      end
  | unionₛ _ 𝔅l => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr s => (s.1, pmap (λ _ o, match o with Some r' => Some (prfn_wit r') | None => None end) s.2)
      end
  | gstructₛ _ _ 𝔅l => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr rs => pmap (λ _ r', prfn_wit r') rs
      end
  | sliceₛ 𝔅 => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr es => (λ r', prfn_wit r') <$> es
      end
  | _ => λ r, match r with inl lr => place_rfn_wit lr | inr e => match e with end end
  end.
```

**`psum_all`** — A property of the payload of a sum *(typing/lstate.v:57)*
```coq
Fixpoint psum_all {A} {F: A → Type} (P: ∀ X, F X → Prop) {Xl} : psum F Xl → Prop :=
  match Xl with
  | [] => λ _, True
  | _ :: _ => λ s, match s with inl a => P _ a | inr s' => psum_all P s' end
  end.
```

**`px_end`** — The split point is computed from the metadata of the split slice *(typing/ltype.v:190)*
```coq
Definition px_end (px: plen) : bool := match px with EndLength _ => true | _ => false end.
```

**`struct_goffsets`** — the offsets of the fields of a struct (generalized: `u` for a fat tail) *(typing/lstate.v:333)*
```coq
Definition struct_goffsets (L: struct_layout) (u: bool) (𝔄l: syn_typel) (pm: ptr_meta) : list nat :=
  if u then tstruct_goffsets L 𝔄l pm else struct_offsets L 𝔄l.
```

**`tstruct_goffsets`** — The offsets of the fields of `gstructₛ L u 𝔄l` for the metadata `pm` of the struct: for `u = false` those of `struct_offsets`; for `u = true` the head fields at the head layout `struct_hlay L` … *(typing/lstate.v:327)*
```coq
Definition tstruct_goffsets (L: struct_layout) (𝔄l: syn_typel) (pm: ptr_meta) : list nat :=
  match last 𝔄l with
  | None => []
  | Some 𝔗 => let H := struct_hlay L (syn_mty <$> removelast 𝔄l) in
      H.(sl_offsets) ++ [hl_tail_offset H (tail_align 𝔗 pm)]
  end.
```

**`tail_align`** — the alignment of a tail at the metadata `pm` (MiniRust's `compute_align` of the tail): that of its value-dependent MiniRust type for a tail with a vtable, its static alignment otherwise *(typing/lstate.v:320)*
```coq
Definition tail_align (𝔗: syn_type) (pm: ptr_meta) : nat :=
  if syn_kind 𝔗 is MKVtable then mty_align (lm_vmty (syn_meta 𝔗) pm) else syn_align 𝔗.
```

**`uk_uniq`** — The referent of a unique borrow is at the root of a referent (`URoot`), unless it is in a view *(typing/lty_wf.v:52)*
```coq
Definition uk_uniq (v: bool) : ukind := if v then UNone else URoot.
```

**`unosibs`** — No sibling of `os` but `i` is valid (decided by computation) *(typing/lpath.v:899)*
```coq
Definition unosibs {F: syn_type → Type} {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l)
    (i: fin (length 𝔄l)) : bool :=
  forallb negb (delete (fin_to_nat i) (hcmap (λ _ (o: option (F _)), if o then true else false) os)).
```

**`vplaceₛ`** — The value of a place element rooted at a value *(typing/vplace.v:37)*
```coq
Notation vplaceₛ 𝔄 := (𝔄 * blk_mapₛ)%ST.
```

**`wpos_blk`** — The contents of a shared-blocked node (at the position of the node, of kind `k`) *(typing/lty_wf.v:68)*
```coq
Definition wpos_blk (s: wpos) (k: ukind) : wpos :=
  WPos (wp_root s) (wp_view s) false false k (wp_op s) (wp_meta s).
```

**`blk_mapₛ`** — The value of a blocking map, as stored in a place element *(typing/lpath.v:69)*
```coq
Notation blk_mapₛ := (listₛ (listₛ boolₛ * positiveₛ))%ST.
```

**`idx_dummy`** — the default index of a refinement witness *(typing/lstate.v:268)*
```coq
Definition idx_dummy : Idx := (1%positive, ∅).
```

**`pat_nth`** — The pattern of the element `j` (of a struct or a slice place) *(typing/ltype.v:533)*
```coq
Definition pat_nth (p: lpat) (j: nat) : lpat := default PatLeaf (pat_struct p !! j).
```

**`pat_own`** — the pattern of an owned pointer: that of its pointee *(typing/lstate.v:885)*
```coq
Definition pat_own (p: lpat) : lpat := match p with PatOwn p' => p' | _ => PatLeaf end.
```

**`pat_shr`** — the pattern of a shared reference: that of its referent *(typing/lstate.v:888)*
```coq
Definition pat_shr (p: lpat) : lpat := match p with PatShrBlocked _ p' => p' | _ => PatLeaf end.
```

**`pat_struct`** — The patterns of the fields of a struct (missing ones are `PatLeaf`) *(typing/lstate.v:890)*
```coq
Definition pat_struct (p: lpat) : list lpat :=
  match p with PatStruct ps => ps | _ => [] end.
```

**`pat_sum`** — the pattern of an enum: that of the payload of its variant *(typing/lstate.v:886)*
```coq
Definition pat_sum (p: lpat) : lpat := match p with PatSum p' => p' | _ => PatLeaf end.
```

**`pat_uniq`** — the pattern of a unique borrow: that of its referent *(typing/lstate.v:884)*
```coq
Definition pat_uniq (p: lpat) : lpat := match p with PatUniq p' => p' | _ => PatLeaf end.
```

**`place_rfn_wit`** — a value witnessing the refinement of a place *(typing/lstate.v:259)*
```coq
Definition place_rfn_wit {𝔄} (r: place_rfn 𝔄) : ~~𝔄 :=
  match r with PlaceIn x => x | PlaceProph x₀ _ _ => x₀ end.
```

**`place_rfn_den`** — the denotation of the refinement of a place: the prophetic value of its current value, or its prophecy *(typing/lstate.v:262)*
```coq
Definition place_rfn_den {𝔄} (r: place_rfn 𝔄) : proph 𝔄 :=
  match r with
  | PlaceIn x => vπ x
  | PlaceProph _ f _ => f
  end.
```

**`PlaceGhost`** — the refinement of a place whose current value is given and whose final value is a prophecy variable *(typing/lstate.v:232)*
```coq
Definition PlaceGhost {𝔄} (x₀: ~~𝔄) (ζi: positive) : place_rfn 𝔄 := …
```

**`arr_rfn`** — the element refinements of a part seen as an array *(typing/ltype.v:260)*
```coq
Definition arr_rfn {𝔄} (k: nat) (xs: list (~~𝔄)) (r: prfn (arrayₛ k 𝔄)) : list (prfn 𝔄) :=
  if decide (length xs = k) then arr_split r else (λ x, inl (PlaceIn x)) <$> xs.
```

**`arr_split`** — the element refinements of an array refinement *(typing/ltype.v:249)*
```coq
Definition arr_split {𝔄 k} (r: prfn (arrayₛ k 𝔄)) : list (prfn 𝔄) :=
  match r with
  | inl (PlaceIn x) => (λ y, inl (PlaceIn y)) <$> array_to_list x
  | inl (PlaceProph x₀ f fb) => imap (λ j y, inl (PlaceProph y
      (λ π, default (vπ y π) (parray_to_list (f π) !! j)) (λ π, fb_chunk (syn_bsize 𝔄) j (fb π))))
      (array_to_list x₀)
  | inr rs => parray_to_list rs
  end.
```

**`fb_chunk`** — the bytes of element `j` of an array of elements of size `sz` *(typing/ltype.v:247)*
```coq
Definition fb_chunk (sz j: nat) (fbs: list fbyte) : list fbyte := take sz (drop (j * sz) fbs).
```

**`blk_lookup`** — the prophecy index of the blocked place at a path *(typing/lpath.v:72)*
```coq
Fixpoint blk_lookup (ζm: blk_map) (q: lpath) : positive :=
  match ζm with
  | [] => 1%positive
  | (q', ζi) :: ζm' => if decide (q = q') then ζi else blk_lookup ζm' q
  end.
```

**`blk_lookup_opt`** — the entry of a blocking map at a path, if there is one *(typing/lpath.v:79)*
```coq
Fixpoint blk_lookup_opt (ζm: blk_map) (q: lpath) : option positive :=
  match ζm with
  | [] => None
  | (q', ζi) :: ζm' => if decide (q = q') then Some ζi else blk_lookup_opt ζm' q
  end.
```

**`syn_pindep`** — the syntactic types whose values do not depend on prophecies (the scalars and their structs) *(typing/lpath.v:102)*
```coq
Fixpoint syn_pindep (𝔄: syn_type) : bool :=
  match 𝔄 with
  | intₛ _ | boolₛ | unitₛ | positiveₛ | thin_ptrₛ | fbytesₛ | rptrₛ _ | vtable_ptrₛ => true
  | gstructₛ _ _ 𝔄l => forallb syn_pindep 𝔄l
  | _ => false
  end.
```

**`blk_rfn`** — the refinement of a blocked leaf: the prophecy of its entry, or without an entry its current value (for a prophecy-independent type) *(typing/lpath.v:115)*
```coq
Definition blk_rfn {𝔄} (x: ~~𝔄) (ζm: blk_map) (q: lpath) : place_rfn 𝔄 :=
  match blk_lookup_opt ζm q with
  | Some ζi => PlaceGhost x ζi
  | None => if syn_pindep 𝔄 then PlaceIn x else PlaceGhost x (blk_lookup ζm q)
  end.
```

**`col_path`** — the paths of a position of the elements of a slice place, except one element *(typing/lpath.v:149)*
```coq
Definition col_path (rc q: lpath) (ko: option nat) (p: lpath) : Prop :=
  ∃ j, ko ≠ Some j ∧ p = rc ++ fcode j ++ q.
```

**`blk_col_filter`** — the blocking map without its entries at the paths of a column (`col_path`) *(typing/lpath.v:174)*
```coq
Definition blk_col_filter (rc q: lpath) (ko: option nat) (ζm: blk_map) : blk_map :=
  filter (λ e, ¬ col_path rc q ko e.1) ζm.
```

**`col_entries`** — the entries of the variables `ξs` of a column at the paths of the elements other than `k` *(typing/slice_absorb_dep.v:202)*
```coq
Definition col_entries (rc q: lpath) (k: nat) (ξs: list positive) : blk_map :=
  col_entries_from rc q k 0 ξs.
```

**`col_entries_from`** — the same from the element `o` on *(typing/slice_absorb_dep.v:160)*
```coq
Fixpoint col_entries_from (rc q: lpath) (k o: nat) (ξs: list positive) : blk_map :=
  match ξs with
  | [] => []
  | ξ :: ξs' => (if decide (o = k) then [] else [(rc ++ fcode o ++ q, ξ)]) ++
      col_entries_from rc q k (S o) ξs'
  end.
```

**`pctx_cfat`** — the hole is reached by the tail fields of structs and the concatenation steps of split slice places *(typing/slice_unblock_own.v:32)*
```coq
Fixpoint pctx_cfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole => true
  | GPField _ u _ K la => u && hnilb la && pctx_cfat K
  | POpened _ _ _ K | PConcatL K _ _ | PConcatR _ K _ => pctx_cfat K
  | _ => false
  end.
```

**`pctx_box_tail`** — the nearest pointer above the hole is a box, whose pointee reaches the hole by such steps (`pctx_cfat`) *(typing/slice_unblock_own.v:44)*
```coq
Fixpoint pctx_box_tail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | GPOwn _ _ K => pctx_cfat K || pctx_box_tail K
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K | PUniq _ K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_box_tail K
  | _ => false
  end.
```

**`vplace_col_finb`** — the bytes recorded for a slice place in a box after the unblock of a column: the final bytes of the blocked leaf of every element (of its borrow; none if nothing was lent) written at its column *(typing/slice_unblock_own.v:57)*
```coq
Definition vplace_col_finb {𝔄 𝔅 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅) (Ke: pctx 𝔇 𝔄) (x: ~~ (vplaceₛ 𝔅))
    : proph (list fbyte) := λ π,
  let fb := default [] (pctx_bget K (length (pctx_get K x.1) * syn_bsize 𝔄) x.1) in
  concat (imap (λ j y,
    let c := list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) fb in
    match blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ pctx_vpath K)) with
    | PlaceIn _ => c
    | PlaceProph _ _ fbp => list_inserts (pctx_hole_offset Ke y) (fbp π) c
    end) (pctx_get K x.1)).
```

**`vplace_acol_finb`** — the bytes recorded for the slice place of an array in a box after the unblock of a column: as `vplace_col_finb`, for the elements of the array *(typing/slice_unblock_arr_own.v:26)*
```coq
Definition vplace_acol_finb {𝔄 𝔅 𝔇} {n} (K: pctx (arrayₛ n 𝔄) 𝔅) (Ke: pctx 𝔇 𝔄) (x: ~~ (vplaceₛ 𝔅))
    : proph (list fbyte) := λ π,
  let fb := default [] (pctx_bget K (n * syn_bsize 𝔄) x.1) in
  concat (imap (λ j y,
    let c := list_slice (j * syn_bsize 𝔄) (syn_bsize 𝔄) fb in
    match blk_rfn (pctx_get Ke y) x.2 (pctx_path Ke (fcode j ++ fcode 0 ++ pctx_vpath K)) with
    | PlaceIn _ => c
    | PlaceProph _ _ fbp => list_inserts (pctx_hole_offset Ke y) (fbp π) c
    end) (array_to_list (pctx_get K x.1))).
```

**`vplace_sumany_col_finb`** — the bytes recorded for a slice place in a box after the unblock of a column inside the payload of the variant `j` of an enum at any variant: as `vplace_col_finb`, at the offset of the leaf in the payload (`pctx_app Ke (PSum EL tyl j a Kc)`) of every element at variant `j`; the other elements keep their bytes *(typing/slice_enum_unblock_own.v:442)*
```coq
Definition vplace_sumany_col_finb {𝔄 𝔅 𝔇 𝔅l} (K: pctx (sliceₛ 𝔄) 𝔅) EL (Ke: pctx (enumₛ EL 𝔅l) 𝔄)
    (tyl: typel 𝔅l) (j: fin (length 𝔅l)) (Kc: pctx 𝔇 (𝔅l !!ₗ j)) (x: ~~ (vplaceₛ 𝔅))
    : proph (list fbyte) := λ π,
  let fb := default [] (pctx_bget K (length (pctx_get K x.1) * syn_bsize 𝔄) x.1) in
  concat (imap (λ i y,
    let c := list_slice (i * syn_bsize 𝔄) (syn_bsize 𝔄) fb in
    match psum_proj j (pctx_get Ke y) with
    | Some a =>
        match blk_rfn (pctx_get Kc a) x.2 (pctx_path Kc (false :: pctx_path Ke (fcode i ++ pctx_vpath K))) with
        | PlaceIn _ => c
        | PlaceProph _ _ fbp => list_inserts (pctx_hole_offset (pctx_app Ke (PSum EL tyl j a Kc)) y) (fbp π) c
        end
    | None => c
    end) (pctx_get K x.1)).
```

**`blk_split_rel`** — the blocking map of the parts of a split slice place, related to that of the whole: the entries below each element at the paths of the element in its part, the others unchanged *(typing/slice_split_place.v:27)*
```coq
Definition blk_split_rel (q: lpath) (k: nat) (ζm ζm': blk_map) : Prop :=
  (∀ t, (∀ s, t ≠ s ++ q) → blk_lookup_opt ζm' t = blk_lookup_opt ζm t) ∧
  (∀ r j, j < k → blk_lookup_opt ζm' (r ++ fcode j ++ fcode 0 ++ q) = blk_lookup_opt ζm (r ++ fcode j ++ q)) ∧
  (∀ r j, blk_lookup_opt ζm' (r ++ fcode j ++ fcode 1 ++ q) = blk_lookup_opt ζm (r ++ fcode (k + j) ++ q)).
```

**`thin_ptr_dummy`** — a dummy location *(typing/lpath.v:5677)*
```coq
Definition thin_ptr_dummy : thin_ptr := (1%positive, 0%Z).
```

**`mty_tfields`** — the fields of a MiniRust tuple type, with their offsets *(typing/own.v:502)*
```coq
Definition mty_tfields (m: mty) : list (nat * mty) := if m is MTuple fs _ _ then fs else [].
```

**`pad_own_at`** — the bytes of a tuple outside its fields *(typing/own.v:95)*
```coq
Definition pad_own_at (l: thin_ptr) (fs: list (nat * mty)) (sz: nat) (bs: list abyte) : iProp Σ :=
  ⌜length bs = sz⌝ ∗
    [∗ list] i ↦ b ∈ bs, if decide (in_field fs i) then emp else (l +ₗ i) ↦b [b].
```

**`pctx_gpos`** — the position of the hole of a context, below a place at a position *(typing/lty_wf.v:494)*
```coq
Fixpoint pctx_gpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) (s: wpos) : wpos :=
  match K with
  | PHole => s
  | GPField _ u _ K la => pctx_gpos K (wpos_field s u (hnilb la))
  | GPOwn _ _ K => pctx_gpos K (wpos_own s)
  | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PSliceAt _ _ _ K =>
      pctx_gpos K (wpos_child s (uk_in (wp_uk s)))
  | PUniq _ K => pctx_gpos K (wpos_uniq s)
  | PShr _ K => pctx_gpos K wpos_shr
  | PResUniq _ K => pctx_gpos K (wpos_res s)
  | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K => pctx_gpos K (wpos_slice s)
  | POpened _ _ _ K => pctx_gpos K (wpos_open s)
  | PAsArray _ _ _ K => pctx_gpos K (wpos_child s (uk_in (wp_uk s)))
  end.
```

**`pctx_thin_ptr`** — the location of the hole (of size `n`) in a place at a location with a value *(typing/lpath.v:1472)*
```coq
Fixpoint pctx_thin_ptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : ~~𝔄 → thin_ptr → thin_ptr :=
  match K in pctx 𝔅 𝔄 return ~~𝔄 → thin_ptr → thin_ptr with
  | PHole => λ _ l, l
  | @GPField _ 𝔄lb 𝔄 𝔄la L u _ K _ => λ x l,
      pctx_thin_ptr K n (phd (psepr x)) (l +ₗ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb))
  | GPOwn _ _ K => λ x _, pctx_thin_ptr K n x.2 x.1.1
  | @PSum _ 𝔄l EL _ i w K => λ x l,
      pctx_thin_ptr K n (psum_proj_or i x w) (l +ₗ enum_offset EL 𝔄l i)
  | @PUnionF _ 𝔄l UL _ _ i w K => λ x l,
      pctx_thin_ptr K n (union_get i x w) (l +ₗ union_offset UL 𝔄l i)
  | POpened _ _ _ K => pctx_thin_ptr K n
  | PUniq _ K => λ x _, pctx_thin_ptr K n (uniq_bor_current x) (uniq_bor_thin_ptr x)
  | PShr _ K => λ x _, pctx_thin_ptr K n x.2 x.1
  | PResUniq _ K => λ x _, pctx_thin_ptr K n (uniq_bor_current x) (uniq_bor_thin_ptr x)
  | PConcatL K _ px => λ xs l, pctx_thin_ptr K n (take (px_len px (length xs)) xs) l
  | @PConcatR _ 𝔄' _ K px => λ xs l,
      pctx_thin_ptr K n (drop (px_len px (length xs)) xs) (l +ₗ (px_len px (length xs) * syn_bsize 𝔄')%nat)
  | PElem w K => λ xs l, pctx_thin_ptr K n (hd w xs) l
  | PAsSlice _ _ K => λ xs l, pctx_thin_ptr K n (array_to_list xs) l
  | PAsArray k _ w K => λ xs l, pctx_thin_ptr K n (parray_set k w xs) l
  | @PSliceAt _ 𝔄' _ px w K => λ xs l,
      pctx_thin_ptr K n (nth (px_len px 0) xs w) (l +ₗ (px_len px 0 * syn_bsize 𝔄')%nat)
  end.
```

**`pctx_movable`** — the hole is a position a sized leaf can be moved out of *(typing/lpath.v:1317)*
```coq
Definition pctx_movable {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool := pctx_gmovable K true.
```

**`pctx_path`** — the path of the hole, from a place at a path *(typing/lpath.v:1193)*
```coq
Fixpoint pctx_path {𝔅 𝔄} (K: pctx 𝔅 𝔄) (q: lpath) : lpath :=
  match K with
  | PHole => q
  | @GPField _ 𝔄lb _ _ _ _ _ K _ => pctx_path K (fcode (length 𝔄lb) ++ q)
  | GPOwn _ _ K => pctx_path K (false :: q)
  | PSum _ _ _ _ K => pctx_path K (false :: q)
  | PUnionF _ _ _ i _ K => pctx_path K (fcode i ++ q)
  | PUniq _ K | PShr _ K | PResUniq _ K => pctx_path K (false :: q)
  | PConcatL K _ _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K => pctx_path K (fcode 0 ++ q)
  | PConcatR _ K _ => pctx_path K (fcode 1 ++ q)
  | POpened _ _ _ K => pctx_path K q
  | PSliceAt _ px _ K => pctx_path K (fcode (px_len px 0) ++ q)
  end.
```

**`prfn_dummy`** — a refinement with a constant denotation *(typing/lpath.v:204)*
```coq
Definition prfn_dummy {𝔄} (x: ~~𝔄) : prfn 𝔄 :=
  inl (PlaceProph x (λ _, vπ x inhabitant) (λ _, [])).
```

**`prfn_list`** — the element refinements of a slice place *(typing/ltype.v:318)*
```coq
Definition prfn_list {𝔄} (r: prfn (sliceₛ 𝔄)) : list (prfn 𝔄) :=
  match r with
  | inl (PlaceIn xs) => (λ x, inl (PlaceIn x)) <$> xs
  | inl _ => []
  | inr es => es
  end.
```

**`prfn_sum`** — the refinement of an enum at a variant, from that of its payload *(typing/lstate.v:704)*
```coq
Definition prfn_sum {EL 𝔄l} (i: fin (length 𝔄l)) (r: prfn (𝔄l !!ₗ i)) : prfn (enumₛ EL 𝔄l) :=
  inr (pinj (F:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) i r).
```

**`shr_num_receipts`** — the number of time receipts held by an owned place for a blocked leaf *(typing/lpath.v:764)*
```coq
Definition shr_num_receipts (e: nat) : nat := match e with O => 0 | S _ => 1 end.
```

**`struct_fields`** — the fields of the MiniRust type of a struct, with their offsets *(typing/bytes_layout.v:699)*
```coq
Definition struct_fields (L: struct_layout) (𝔄l: syn_typel) : list (nat * mty) :=
  zip (struct_offsets L 𝔄l) (syn_mty <$> 𝔄l).
```

**`uf_pat`** — the valid entries of a union whose valid fields are the siblings and the field `i` *(typing/lpath.v:894)*
```coq
Definition uf_pat {F: syn_type → Type} {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l)
    (i: fin (length 𝔄l)) : list bool :=
  <[fin_to_nat i := true]> (hcmap (λ _ o, bool_decide (is_Some o)) os).
```

**`uniq_bor_retype`** — the value of a unique borrow with a current value of another type *(typing/lpath.v:851)*
```coq
Definition uniq_bor_retype {𝔄 𝔅} (m: ~~ (uniq_borₛ 𝔄)) (y: ~~𝔅) : ~~ (uniq_borₛ 𝔅) :=
  match m with (l, _, ξi, d, g, idx) => (l, y, ξi, d, g, idx) end.
```

**`urfn_entries`** — the refinements of the entries of an unfolded union *(typing/lpath.v:265)*
```coq
Fixpoint urfn_entries {𝔅l} (fs: hlist (λ 𝔅, option (~~𝔅 → blk_map → lpath → prfn 𝔅)) 𝔅l)
    (ζm: blk_map) (q: lpath) (j: nat) :
    plist (λ 𝔅, option (~~𝔅)) 𝔅l → plist (λ 𝔅, option (prfn 𝔅)) 𝔅l :=
  match fs in hlist _ 𝔅l return plist (λ 𝔅, option (~~𝔅)) 𝔅l → plist (λ 𝔅, option (prfn 𝔅)) 𝔅l with
  | +[] => λ _, -[]
  | ofn +:: fs' => λ xs,
      match ofn, phd xs with Some f, Some y => Some (f y ζm (fcode j ++ q)) | _, _ => None end
        -:: urfn_entries fs' ζm q (S j) (ptl xs)
  end.
```

#### Place types

**`lpath`** — paths from the root of a place: field selectors, innermost first *(typing/lpath.v:66)*
```coq
Notation lpath := (list bool).
```

**`blk_map`** — blocking maps: the prophecy indices of the blocked places, by path *(typing/lpath.v:70)*
```coq
Notation blk_map := (list (list bool * positive)).
```

**`StructLty`** — the place type of a struct without an unsized tail *(typing/ltype.v:1063)*
```coq
Notation StructLty L lts := (GStructLty L false lts).
```

**`ArrayFieldsLty`** — the place type of an unfolded array *(typing/array.v:25)*
```coq
Notation ArrayFieldsLty n 𝔄 lts := (StructLty (array_lay n 𝔄) lts) (only parsing).
```

**`tstruct_fplace`** — the place of a struct with a slice tail at a fat position: its head fields and its tail as a leaf *(typing/place_fat.v:42)*
```coq
Notation tstruct_fplace L tyl ty :=
  (GStructLty L true (hmap (λ _ ty', OfTy ty') tyl h++ +[OfTy (slice_ty ty)])).
```

**`tstruct_lplace`** — the place of a struct with an unsized tail: its fields, the tail included, as leaves *(typing/place_fat.v:46)*
```coq
Notation tstruct_lplace L tyl ty := (GStructLty L true (hmap (λ _ ty', OfTy ty') (tyl h++ +[ty]))).
```

**`lty_fold`** — the type of a place type, once folded *(typing/ltype.v:674)*
```coq
Fixpoint lty_fold {𝔄} (lt: lty 𝔄) : type 𝔄 :=
  match lt in lty 𝔄 return type 𝔄 with
  | OfTy ty => ty
  | UniqBlocked ty _ => ty
  | UniqLty lt κ => uniq_ty κ (lty_fold lt)
  | OwnPtrLty n lt => own_ty n (lty_fold lt)
  | GStructLty L u lts => gstruct_ty L u (hmap (λ _ lt, lty_fold lt) lts)
  | ShrBlocked lt _ => lty_fold lt
  | @SumLty _ EL tyl i lt => @enum_ty _ _ _ EL (hlist_set tyl i (lty_fold lt))
  | ShrLty lt κ => shr_ty κ (lty_fold lt)
  | OfRes ty => ty
  | ResUniqLty lt κ => uniq_ty κ (lty_fold lt)
  | Moved ty => ty
  | SliceLty lt => slice_ty (lty_fold lt)
  | SliceAtLty lt _ _ => slice_ty (lty_fold lt)
  | ArrayLty _ lt => slice_ty (lty_fold lt)
  | ConcatLty l _ _ => lty_fold l
  | AsSliceLty n ty _ => array_ty n ty
  | UnionLty UL tyl lts => union_ty UL (uftys tyl
      (hmap (λ _ ol, match ol with Some lt => Some (lty_fold lt) | None => None end) lts))
  | OpenedLty _ ty _ _ => ty
  | DropBlocked ty _ => ty
  | AsArrayLty _ ty _ _ => slice_ty ty
  | SumAnyLty EL lts => enum_ty EL (hmap (λ _ lt, lty_fold lt) lts)
  | MaybeMoved _ ty => ty
  end.
```

**`lty_pat`** — the pattern of a place type (its blocked lifetimes) *(typing/ltype.v:505)*
```coq
Fixpoint lty_pat {𝔄} (lt: lty 𝔄) : lpat :=
  match lt with
  | OfTy _ => PatLeaf
  | UniqBlocked _ κ => PatUniqBlocked κ
  | UniqLty lt _ => PatUniq (lty_pat lt)
  | OwnPtrLty _ lt => PatOwn (lty_pat lt)
  | GStructLty _ _ lts => PatStruct (hcmap (λ _ lt, lty_pat lt) lts)
  | ShrBlocked lt κ => PatShrBlocked κ (lty_pat lt)
  | SumLty _ _ _ lt => PatSum (lty_pat lt)
  | ShrLty _ _ => PatLeaf
  | OfRes _ => PatLeaf
  | ResUniqLty lt _ => PatUniq (lty_pat lt)
  | Moved _ => PatLeaf
  | SliceLty lt => PatStruct [lty_pat lt]
  | SliceAtLty lt _ lt_x => PatStruct [lty_pat lt; lty_pat lt_x]
  | ArrayLty n lt => PatStruct (replicate n (lty_pat lt))
  | ConcatLty l r _ => PatStruct [lty_pat l; lty_pat r]
  | AsSliceLty _ _ lt => PatStruct [lty_pat lt]
  | UnionLty _ _ lts =>
      PatSum (PatStruct (hcmap (λ _ ol, match ol with Some lt => lty_pat lt | None => PatLeaf end) lts))
  | OpenedLty lt _ κo κl => PatOpened κo κl (lty_pat lt)
  | DropBlocked _ _ => PatLeaf
  | AsArrayLty _ _ _ lt => PatStruct [lty_pat lt]
  | SumAnyLty _ lts => PatSum (PatStruct (hcmap (λ _ lt, lty_pat lt) lts))
  | MaybeMoved _ _ => PatLeaf
  end.
```

**`pat_blk_lfts`** — the blocked lifetimes of a pattern *(typing/lstate.v:899)*
```coq
Fixpoint pat_blk_lfts (p: lpat) : list lft :=
  match p with
  | PatLeaf => []
  | PatUniq p' => pat_blk_lfts p'
  | PatUniqBlocked α => [α]
  | PatOwn p' => pat_blk_lfts p'
  | PatStruct ps =>
      (fix go ps := match ps with [] => [] | p :: ps => pat_blk_lfts p ++ go ps end) ps
  | PatSum p' => pat_blk_lfts p'
  | PatShrBlocked α p' => α :: pat_blk_lfts p'
  (* The lifetime kept alive by the tokens, and the blocked lifetimes of the contents. *)
  | PatOpened κo _ p' => κo :: pat_blk_lfts p'
  end.
```

**`lty_size`** — the size in bytes of a place type *(typing/ltype.v:717)*
```coq
Definition lty_size {𝔄} (lt: lty 𝔄) : nat := syn_bsize 𝔄.
```

**`lty_align`** — the alignment of a place type *(typing/ltype.v:719)*
```coq
Definition lty_align {𝔄} (lt: lty 𝔄) : nat := syn_align 𝔄.
```

**`lty_rfn`** — the refinement of a place type, from its value, blocking map and path *(typing/lpath.v:291)*
```coq
Fixpoint lty_rfn {𝔄} (lt: lty 𝔄) : ~~𝔄 → blk_map → lpath → prfn 𝔄 :=
  match lt in lty 𝔄 return ~~𝔄 → blk_map → lpath → prfn 𝔄 with
  | OfTy _ => λ x _ _, inl (PlaceIn x)
  (* A blocked leaf: the prophecy of the entry of the blocking map at its path, or its
     current value without an entry ([blk_rfn]). *)
  | UniqBlocked _ _ => λ x ζm q, inl (blk_rfn x ζm q)
  (* A nested unique borrow: the referent location, the refinement of the
     referent (below the path [false :: q]) and the prophecy variable id. *)
  | UniqLty lt _ => λ x ζm q,
      inr (uniq_bor_thin_ptr x, lty_rfn lt (uniq_bor_current x) ζm (false :: q), uniq_bor_ξi x)
  (* A box: its location and bytes, and the refinement of the pointee (below the path
     [false :: q]). *)
  | OwnPtrLty _ lt => λ x ζm q, inr (x.1.1, x.1.2, lty_rfn lt x.2 ζm (false :: q))
  (* A struct: the refinements of the fields (field [j] below the path [fcode j ++ q]). *)
  | GStructLty _ _ lts => λ x ζm q, inr ((fix go {𝔅l} (lts: hlist lty 𝔅l) (j: nat) :
        plist (~~) 𝔅l → plist (λ 𝔅, prfn 𝔅) 𝔅l :=
      match lts in hlist _ 𝔅l return plist (~~) 𝔅l → plist (λ 𝔅, prfn 𝔅) 𝔅l with
      | +[] => λ _, -[]
      | lt +:: lts' => λ x, lty_rfn lt (phd x) ζm (fcode j ++ q) -:: go lts' (S j) (ptl x)
      end) _ lts 0 x)
  (* A shared-blocked place keeps the refinement of its contents. *)
  | ShrBlocked lt _ => lty_rfn lt
  (* A sum at variant [i]: the refinement of the payload (below the path
     [false :: q]) and the padding. (If the value is of another variant, the place is
     not owned, see [sum_node]; the refinement is a constant.) *)
  | SumLty _ _ i lt => λ x ζm q,
      match psum_proj i x with
      | Some y => prfn_sum i (lty_rfn lt y ζm (false :: q))
      | None => prfn_dummy x
      end
  (* An unfolded union: its chunks and the refinements of its valid entries (field [j] below
     the path [fcode j ++ q]), if its valid entries are those of the valid fields (otherwise
     the place is not owned, see [union_cnode]; the refinement is a constant). *)
  | UnionLty _ _ lts => λ x ζm q,
      if decide (upat_p x.2 = hcmap (λ _ ol, bool_decide (is_Some ol)) lts) then
        inr (x.1, urfn_entries
          (hmap (λ _ ol, match ol with Some lt => Some (lty_rfn lt) | None => None end) lts)
          ζm q 0 x.2)
      else prfn_dummy x
  (* A shared reference (whose referent does not change) keeps its value. *)
  | ShrLty _ _ => λ x _ _, inl (PlaceIn x)
  (* A resolved leaf keeps its value; a resolved unique borrow is refined as a nested
     unique borrow. *)
  | OfRes _ => λ x _ _, inl (PlaceIn x)
  | ResUniqLty lt _ => λ x ζm q,
      inr (uniq_bor_thin_ptr x, lty_rfn lt (uniq_bor_current x) ζm (false :: q), uniq_bor_ξi x)
  (* A moved-out leaf keeps its (irrelevant) value. *)
  | Moved _ => λ x _ _, inl (PlaceIn x)
  (* A drop-blocked leaf keeps its value. *)
  | DropBlocked _ _ => λ x _ _, inl (PlaceIn x)
  (* Slice places: the list of the refinements of the elements (element [j] below the path
     [fcode j ++ q], the parts of a split slice below [fcode 0 ++ q] and [fcode 1 ++ q]). The
     elements of [ArrayLty n lt] beyond the [n]-th ones (which it does not own) keep their
     values, so that the refinement has the length of the value. *)
  | SliceLty lt => λ xs ζm q, inr (imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) xs)
  (* The focused element [px_len px 0] at the place type [lt_x], at the path of the element. *)
  | SliceAtLty lt px lt_x => λ xs ζm q, inr (imap (λ j x, if decide (j = px_len px 0)
      then lty_rfn lt_x x ζm (fcode j ++ q) else lty_rfn lt x ζm (fcode j ++ q)) xs)
  | ArrayLty n lt => λ xs ζm q,
      inr (imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) (take n xs) ++
        ((λ x, inl (PlaceIn x)) <$> drop n xs))

  | ConcatLty lt1 lt2 px => λ xs ζm q,
      inr (prfn_list (lty_rfn lt1 (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q)) ++
        prfn_list (lty_rfn lt2 (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q)))
  (* An array viewed as a slice: the refinements of its elements, as the fields of the
     array. *)
  | AsSliceLty n _ lt => λ xs ζm q,
      inr (parray_set n (pmap (G:=λ 𝔅, prfn 𝔅) (λ _ x, inl (PlaceIn x)) xs)
        (prfn_list (lty_rfn lt (array_to_list xs) ζm (fcode 0 ++ q))))
  (* A part seen as an array: the element refinements of the array refinement
     ([arr_split]); the elements beyond the [k]-th ones keep their values, as for
     [ArrayLty]. *)
  | AsArrayLty k _ w lt => λ xs ζm q,
      inr (arr_rfn k xs (lty_rfn lt (parray_set k w xs) ζm (fcode 0 ++ q)))
  (* An opened node is transparent (same value, same path). *)
  | OpenedLty lt _ _ _ => lty_rfn lt
  (* An enum at any variant: as a sum at the variant [j] of the value (the payloads of all
     variants are below the path [false :: q]). *)
  | SumAnyLty _ lts => λ x ζm q, let 'xinj j y := to_xsum x in
      prfn_sum j ((hmap (λ _ lt, lty_rfn lt) lts +!! j) y ζm (false :: q))
  (* A maybe-moved leaf keeps its value (the value it had when moved out, if moved out). *)
  | MaybeMoved _ _ => λ x _ _, inl (PlaceIn x)
  end.
```

**`prfn_den`** — the denotation of a refinement *(typing/lstate.v:482)*
```coq
Fixpoint prfn_den {𝔄} : prfn 𝔄 → proph 𝔄 := …
```

**`lty_num_receipts`** — the number of time receipts of a place type *(typing/lpath.v:791)*
```coq
Fixpoint lty_num_receipts {𝔄} (lt: lty 𝔄) (e mm: nat) : nat :=
  match lt with
  | UniqBlocked _ _ => S e
  | ShrBlocked lt _ => shr_num_receipts e + lty_num_receipts lt e mm
  | UniqLty lt _ | ResUniqLty lt _ => lty_num_receipts lt (e + mm + 1) 0
  | OwnPtrLty _ lt => lty_num_receipts lt e (S mm)
  | SumLty _ _ _ lt | OpenedLty lt _ _ _ => lty_num_receipts lt e mm
  (* The receipts of all valid fields of an unfolded union. *)
  | UnionLty _ _ lts =>
      hsum (λ _ ol, match ol with Some lt => lty_num_receipts lt e mm | None => 0 end) lts
  | ShrLty lt _ => lty_num_receipts lt e (S mm)
  | GStructLty _ _ lts => hsum (λ _ lt, lty_num_receipts lt e mm) lts
  (* One batch per column of the elements of a uniform slice. *)
  | SliceLty lt => lty_ncol lt e mm
  (* The columns, and the receipts of the focused element (E7). *)
  | SliceAtLty lt _ lt_x => lty_ncol lt e mm + lty_num_receipts lt_x e mm
  | ArrayLty n lt => n * lty_num_receipts lt e mm
  | ConcatLty lt1 lt2 _ => lty_num_receipts lt1 e mm + lty_num_receipts lt2 e mm
  | AsSliceLty _ _ lt | AsArrayLty _ _ _ lt => lty_num_receipts lt e mm
  (* The receipts of the variant that holds the most (the variant is not known statically). *)
  | SumAnyLty _ lts => foldr max 0 (hcmap (λ _ lt, lty_num_receipts lt e mm) lts)
  | _ => 0
  end.
```

**`lty_ncol`** — the receipts of the elements of a uniform slice place: one batch per column, with those of every variant of an enum at any variant *(typing/lpath.v:771)*
```coq
Fixpoint lty_ncol {𝔄} (lt: lty 𝔄) (e mm: nat) : nat :=
  match lt with
  | UniqBlocked _ _ => S e
  | ShrBlocked lt _ => shr_num_receipts e + lty_ncol lt e mm
  | UniqLty lt _ | ResUniqLty lt _ => lty_ncol lt (e + mm + 1) 0
  | OwnPtrLty _ lt => lty_ncol lt e (S mm)
  | SumLty _ _ _ lt | OpenedLty lt _ _ _ => lty_ncol lt e mm
  | UnionLty _ _ lts =>
      hsum (λ _ ol, match ol with Some lt => lty_ncol lt e mm | None => 0 end) lts
  | ShrLty lt _ => lty_ncol lt e (S mm)
  | GStructLty _ _ lts => hsum (λ _ lt, lty_ncol lt e mm) lts
  | SliceLty lt => lty_ncol lt e mm
  | SliceAtLty lt _ lt_x => lty_ncol lt e mm + lty_ncol lt_x e mm
  | ArrayLty n lt => n * lty_ncol lt e mm
  | ConcatLty lt1 lt2 _ => lty_ncol lt1 e mm + lty_ncol lt2 e mm
  | AsSliceLty _ _ lt | AsArrayLty _ _ _ lt => lty_ncol lt e mm
  | SumAnyLty _ lts => hsum (λ _ lt, lty_ncol lt e mm) lts
  | _ => 0
  end.
```

**`syn_vsized`** — the values are at the size of their MiniRust type (all but slices of unsized elements) *(typing/ltype.v:1592)*
```coq
Definition syn_vsized (𝔄: syn_type) : bool :=
  match 𝔄 with sliceₛ 𝔅 => syn_sized 𝔅 | _ => true end.
```

**`syn_nslice`** — not a slice type *(typing/lty_wf.v:936)*
```coq
Definition syn_nslice (𝔄: syn_type) : bool := if 𝔄 is sliceₛ _ then false else true.
```

**`syn_msize`** — the size of the pointee of a pointer at a metadata *(typing/ltype.v:5737)*
```coq
Definition syn_msize (𝔄: syn_type) (pm: ptr_meta) : nat :=
  match 𝔄 with
  | sliceₛ 𝔅 => ((if pm is PMLen n then n else 0) * syn_bsize 𝔅)%nat
  | gstructₛ L u 𝔄l => if u then mty_size (lm_vmty (syn_meta (gstructₛ L u 𝔄l)) pm)
      else syn_bsize (gstructₛ L u 𝔄l)
  | pcellₛ lm => mty_size (lm_vmty (syn_meta (pcellₛ lm)) pm)
  | uninit_lmₛ lm => mty_size (lm_vmty (syn_meta (uninit_lmₛ lm)) pm)
  | dynₛ 𝔐 => mty_size (lm_vmty (syn_meta (dynₛ 𝔐)) pm)
  | 𝔄' => syn_bsize 𝔄'
  end.
```

#### Place contexts and programs

**`pctx_set`** — the value with the hole of the context replaced *(typing/lpath.v:1171)*
```coq
Fixpoint pctx_set {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → ~~𝔅 → ~~𝔄 :=
  match K in pctx 𝔅 𝔄 return ~~𝔄 → ~~𝔅 → ~~𝔄 with
  | PHole => λ _ y, y
  | @GPField _ 𝔄lb 𝔄 𝔄la _ _ _ K _ => λ x y,
      papp (Xl:=𝔄lb) (Yl:=𝔄 :: 𝔄la) (psepl x) (pctx_set K (phd (psepr x)) y -:: ptl (psepr x))
  | GPOwn _ _ K => λ x y, (x.1, pctx_set K x.2 y)
  | PSum _ _ i w K => λ x y, (pinj i (pctx_set K (psum_proj_or i x w) y))
  | PUniq _ K => λ x y, uniq_bor_set_current x (pctx_set K (uniq_bor_current x) y)
  | PShr _ K => λ x y, (x.1, pctx_set K x.2 y)
  | PResUniq _ K => λ x y, uniq_bor_set_current x (pctx_set K (uniq_bor_current x) y)
  | PConcatL K _ px => λ xs y, pctx_set K (take (px_len px (length xs)) xs) y ++ drop (px_len px (length xs)) xs
  | PConcatR _ K px => λ xs y, take (px_len px (length xs)) xs ++ pctx_set K (drop (px_len px (length xs)) xs) y
  | PElem w K => λ xs y, pctx_set K (hd w xs) y :: tail xs
  | PAsSlice n _ K => λ xs y, parray_set n xs (pctx_set K (array_to_list xs) y)
  | PUnionF _ _ _ i w K => λ x y, union_put i x (pctx_set K (union_get i x w) y)
  | POpened _ _ _ K => pctx_set K
  | PAsArray k _ w K => λ xs y,
      take (length xs) (array_to_list (pctx_set K (parray_set k w xs) y)) ++ drop k xs
  | PSliceAt _ px w K => λ xs y, <[px_len px 0 := pctx_set K (nth (px_len px 0) xs w) y]> xs
  end.
```

**`pctx_app`** — the composition of contexts: the hole of `K1` filled by `K2` *(typing/lpath.v:5695)*
```coq
Fixpoint pctx_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) {struct K1} : pctx ℭ 𝔄 :=
  match K1 in pctx 𝔅 𝔄 return pctx ℭ 𝔅 → pctx ℭ 𝔄 with
  | PHole => λ K2, K2
  | GPField L u lb K la => λ K2, GPField L u lb (pctx_app K K2) la
  | GPOwn b n K => λ K2, GPOwn b n (pctx_app K K2)
  | @PSum _ _ EL tyl i w K => λ K2, @PSum _ _ EL tyl i w (pctx_app K K2)
  | @PUnionF _ _ UL tyl os i w K => λ K2, @PUnionF _ _ UL tyl os i w (pctx_app K K2)
  | POpened ty κo κl K => λ K2, POpened ty κo κl (pctx_app K K2)
  | PUniq κ K => λ K2, PUniq κ (pctx_app K K2)
  | PShr κ K => λ K2, PShr κ (pctx_app K K2)
  | PResUniq κ K => λ K2, PResUniq κ (pctx_app K K2)
  | PConcatL K r px => λ K2, PConcatL (pctx_app K K2) r px
  | PConcatR l K px => λ K2, PConcatR l (pctx_app K K2) px
  | PElem w K => λ K2, PElem w (pctx_app K K2)
  | PAsSlice n ty K => λ K2, PAsSlice n ty (pctx_app K K2)
  | PAsArray k ty w K => λ K2, PAsArray k ty w (pctx_app K K2)
  | PSliceAt lt px w K => λ K2, PSliceAt lt px w (pctx_app K K2)
  end K2.
```

**`pctx_vpath`** — the path of the hole of a context below a place rooted at a value *(typing/lpath.v:5538)*
```coq
Definition pctx_vpath {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lpath :=
  match K with
  | GPOwn _ _ K' => pctx_path K' []
  | PUniq _ K' => pctx_path K' []
  | PShr _ K' => pctx_path K' []
  | PResUniq _ K' => pctx_path K' []
  | K' => pctx_path K' []
  end.
```

**`pctx_vloc`** — the location of the hole of a context below a place rooted at a value *(typing/lpath.v:5688)*
```coq
Definition pctx_vloc {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) (x: ~~𝔄) : thin_ptr :=
  pctx_thin_ptr K n x thin_ptr_dummy.
```

**`pctx_pos`** — the position of the hole of a context *(typing/lty_wf.v:509)*
```coq
Definition pctx_pos {𝔅 𝔄} (K: pctx 𝔅 𝔄) : wpos := pctx_gpos K wpos_top.
```

**`pctx_in`** — the value is of the variants, valid union fields and slice lengths of the context *(typing/lpath.v:1450)*
```coq
Fixpoint pctx_in {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → Prop :=
  match K in pctx 𝔅 𝔄 return ~~𝔄 → Prop with
  | PHole => λ _, True
  | GPField _ _ _ K _ => λ x, pctx_in K (phd (psepr x))
  | GPOwn _ _ K | PShr _ K => λ x, pctx_in K x.2
  | PSum _ _ i _ K => λ x, match psum_proj i x with Some y => pctx_in K y | None => False end
  (* The valid entries are those of the valid fields. *)
  | PUnionF _ _ os i _ K => λ x, upat_p x.2 = uf_pat os i ∧
      match x.2 -!! i with Some y => pctx_in K y | None => False end
  | POpened _ _ _ K => pctx_in K
  | PUniq _ K | PResUniq _ K => λ x, pctx_in K (uniq_bor_current x)
  | PConcatL K r px => λ xs, px_ok px ∧ px_len px (length xs) ≤ length xs ∧ pctx_sstep K ∧ lty_pshape r ∧
      pctx_in K (take (px_len px (length xs)) xs)
  | PConcatR l K px => λ xs, px_ok px ∧ px_len px (length xs) ≤ length xs ∧ lty_pshape l ∧ pctx_sstep K ∧
      pctx_in K (drop (px_len px (length xs)) xs)
  | PElem w K => λ xs, length xs = 1 ∧ pctx_in K (hd w xs)
  | PAsSlice _ _ K => λ xs, pctx_sstep K ∧ pctx_in K (array_to_list xs)
  | PAsArray k _ w K => λ xs, length xs = k ∧ pctx_in K (parray_set k w xs)
  | PSliceAt _ px w K => λ xs, px_ok px ∧ px_len px 0 < length xs ∧ pctx_in K (nth (px_len px 0) xs w)
  end.
```

**`pctx_mode`** — the number of laters of the hole, in a place with `m` laters *(typing/lpath.v:1498)*
```coq
Fixpoint pctx_mode {𝔅 𝔄} (K: pctx 𝔅 𝔄) (m: nat) : nat :=
  match K with
  | PHole => m
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_mode K m
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_mode K m
  | GPOwn _ _ K | PUniq _ K | PShr _ K | PResUniq _ K => pctx_mode K (m + 1)
  end.
```

**`pctx_hmode`** — the number of laters of the hole, if it is in `Owned` mode *(typing/pctx_acc.v:404)*
```coq
Fixpoint pctx_hmode {𝔅 𝔄} (K: pctx 𝔅 𝔄) (m: nat) : nat :=
  match K with
  | PHole => m
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_hmode K m
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K => pctx_hmode K m
  | GPOwn _ _ K | PShr _ K | PResUniq _ K => pctx_hmode K (m + 1)
  | PUniq _ K => pctx_hmode K 0
  end.
```

**`pctx_ne`** — the depth argument `e` of the receipt count at the hole (`lty_num_receipts`), from `e` and `mm` at the root *(typing/lpath.v:1915)*
```coq
Fixpoint pctx_ne {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e mm: nat) : nat :=
  match K with
  | PHole => e
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_ne K e mm
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_ne K e mm
  | GPOwn _ _ K | PShr _ K => pctx_ne K e (S mm)
  | PUniq _ K | PResUniq _ K => pctx_ne K (e + mm + 1) 0
  end.
```

**`pctx_nmm`** — the argument `mm` of the receipt count at the hole, from `e` and `mm` at the root *(typing/lpath.v:1925)*
```coq
Fixpoint pctx_nmm {𝔅 𝔄} (K: pctx 𝔅 𝔄) (e mm: nat) : nat :=
  match K with
  | PHole => mm
  | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_nmm K e mm
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_nmm K e mm
  | GPOwn _ _ K | PShr _ K => pctx_nmm K e (S mm)
  | PUniq _ K | PResUniq _ K => pctx_nmm K (e + mm + 1) 0
  end.
```

**`pctx_vne`** — `pctx_ne` at `0 0` below the root owned pointer, if any *(typing/lpath.v:5585)*
```coq
Definition pctx_vne {𝔅 𝔄} (K: pctx 𝔅 𝔄) : nat :=
  match K with GPOwn _ _ K' => pctx_ne K' 0 0 | K' => pctx_ne K' 0 0 end.
```

**`pctx_vnmm`** — `pctx_nmm` at `0 0` below the root owned pointer, if any *(typing/lpath.v:5587)*
```coq
Definition pctx_vnmm {𝔅 𝔄} (K: pctx 𝔅 𝔄) : nat :=
  match K with GPOwn _ _ K' => pctx_nmm K' 0 0 | K' => pctx_nmm K' 0 0 end.
```

**`pctx_holeb`** — the context is the empty one *(typing/lpath.v:4302)*
```coq
Definition pctx_holeb {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool := match K with PHole => true | _ => false end.
```

**`pctx_uend`** — the hole is the whole referent of the innermost unique borrow (its lifetime) *(typing/pctx_acc.v:380)*
```coq
Fixpoint pctx_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) : option lft :=
  match K with
  | PHole => None
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PShr _ K | PResUniq _ K => pctx_uend K
  | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
  | PAsArray _ _ _ K => pctx_uend K
  | PUniq κ K => match K with PHole => Some κ | _ => pctx_uend K end
  end.
```

**`pctx_balv`** — the lifetime to keep alive for a mutable borrow of the hole *(typing/place_puniq.v:1729)*
```coq
Definition pctx_balv {𝔅 𝔄} (K: pctx 𝔅 𝔄) (α: lft) : lft :=
  match pctx_uend K with Some _ => α | None => static end.
```

**`pctx_gopen`** — the hole is in the contents of an opened node below the innermost unique borrow *(typing/lpath.v:5208)*
```coq
Fixpoint pctx_gopen {𝔅 𝔄} (K: pctx 𝔅 𝔄) (b: bool) : bool :=
  match K with
  | PHole => b
  | POpened _ _ _ K => pctx_gopen K true
  | PUniq _ K | PResUniq _ K | PShr _ K => pctx_gopen K false
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
  | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_gopen K b
  end.
```

**`pctx_gukpos`** — the kind of the position of the hole below the unique borrows *(typing/lpath.v:1323)*
```coq
Fixpoint pctx_gukpos {𝔅 𝔄} (K: pctx 𝔅 𝔄) (k: ukind) : ukind :=
  match K with
  | PHole => k
  | GPField _ u _ K la => pctx_gukpos K (uk_field k u (hnilb la))
  | GPOwn _ _ K => pctx_gukpos K (uk_own k)
  | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PSliceAt _ _ _ K => pctx_gukpos K (uk_in k)
  | PUniq _ K | PResUniq _ K => pctx_gukpos K URoot
  | PShr _ K => pctx_gukpos K UNone
  | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K => pctx_gukpos K (uk_slice k)
  (* The array of a part is at a position that is not fat. *)
  | PAsArray _ _ _ K => pctx_gukpos K (uk_in k)
  (* The contents of an opened node are at its position (for their bytes, [pctx_gopen]). *)
  | POpened _ _ _ K => pctx_gukpos K k
  end.
```

**`pctx_reset`** — the value of the root with the hole replaced by a value of another type *(typing/lpath.v:5376)*
```coq
Fixpoint pctx_reset {𝔅 𝔄} (K: pctx 𝔅 𝔄) {𝔅'} : ~~𝔄 → ~~𝔅' → ~~(pctx_root K 𝔅') :=
  match K as K0 in pctx _ 𝔄0 return ~~𝔄0 → ~~𝔅' → ~~(pctx_root K0 𝔅') with
  | PHole => λ _ y, y
  | @GPField _ 𝔄lb _ 𝔄la _ _ _ K _ => λ x y,
      papp (Xl:=𝔄lb) (Yl:=_ :: 𝔄la) (psepl x) (pctx_reset K (phd (psepr x)) y -:: ptl (psepr x))
  | GPOwn _ _ K => λ x y, (x.1, pctx_reset K x.2 y)
  | PSum _ _ i w K => λ x y, pctx_reset K (psum_proj_or i x w) y
  | PUnionF _ _ _ i w K => λ x y, pctx_reset K (union_get i x w) y
  | POpened _ _ _ K => pctx_reset K
  | PUniq _ K => λ x y, uniq_bor_retype x (pctx_reset K (uniq_bor_current x) y)
  | PShr _ K => λ x y, (x.1, pctx_reset K x.2 y)
  | PResUniq _ K => λ x y, uniq_bor_retype x (pctx_reset K (uniq_bor_current x) y)
  | PConcatL K _ px => λ xs y, pctx_reset K (take (px_len px (length xs)) xs) y
  | PConcatR _ K px => λ xs y, pctx_reset K (drop (px_len px (length xs)) xs) y
  | PElem w K => λ xs y, pctx_reset K (hd w xs) y
  | PAsSlice _ _ K => λ xs y, pctx_reset K (array_to_list xs) y
  | PAsArray k _ w K => λ xs y, pctx_reset K (parray_set k w xs) y
  | PSliceAt _ px w K => λ xs y, pctx_reset K (nth (px_len px 0) xs w) y
  end.
```

**`pctx_retype`** — the context with a hole of another type *(typing/lpath.v:5355)*
```coq
Fixpoint pctx_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) (𝔅': syn_type) : pctx 𝔅' (pctx_root K 𝔅') :=
  match K as K0 in pctx _ _ return pctx 𝔅' (pctx_root K0 𝔅') with
  | PHole => PHole
  | GPField L u lb K la => GPField L u lb (pctx_retype K 𝔅') la
  | GPOwn b n K => GPOwn b n (pctx_retype K 𝔅')
  | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K
  | POpened _ _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K =>
      pctx_retype K 𝔅'
  | PUniq κ K => PUniq κ (pctx_retype K 𝔅')
  | PShr κ K => PShr κ (pctx_retype K 𝔅')
  | PResUniq κ K => PResUniq κ (pctx_retype K 𝔅')
  end.
```

**`uniq_bor_set_meta`** — the value of a unique borrow with its depths and index replaced *(typing/lpath.v:846)*
```coq
Definition uniq_bor_set_meta {𝔄} (m: ~~ (uniq_borₛ 𝔄)) (d g: nat) (idx: Idx) :
    ~~ (uniq_borₛ 𝔄) :=
  match m with (l, y, ξi, _, _, _) => (l, y, ξi, d, g, idx) end.
```

**`Idx`** — the indices of borrows *(lifetime/lifetime_full.v:902)*
```coq
Definition Idx: Type := slice_name * gset nat.
```

**`shr_root_expr`** — the address of the referent of a pointer value *(typing/lpath.v:880)*
```coq
Notation shr_root_expr 𝔄 e := (ptr_addr (syn_kind 𝔄) e).
```

**`root_size_expr`** — the program computing the size of the pointee of a fat pointer *(typing/place_resolve.v:1687)*
```coq
Definition root_size_expr (𝔄: syn_type) (e: expr) : expr :=
  UnOp (SizeOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp e).
```

**`root_align_expr`** — the program computing the alignment of the pointee of a fat pointer *(typing/place_resolve.v:1692)*
```coq
Definition root_align_expr (𝔄: syn_type) (e: expr) : expr :=
  UnOp (AlignOfOp (lm_strategy (syn_meta 𝔄))) (UnOp MetaOp e).
```

**`skipn`** — a sequence of `k` program steps *(typing/place_resolve.v:90)*
```coq
Fixpoint skipn (k: nat) : expr :=
  match k with O => #☠ | S k => Skip;; skipn k end%E.
```

#### Side conditions and conversions

**`PctxNoShr`** — the hole is below no shared reference and no resolved unique borrow *(typing/lpath.v:1274)*
```coq
Class PctxNoShr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_no_shr_holds : pctx_no_shr K.
```

**`pctx_no_res`** — structural: the first view step on the path, if any, is a shared reference (no resolved-`&uniq` step above it) *(typing/lpath.v:1279)*
```coq
Fixpoint pctx_no_res {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
  match K with
  | PHole | PShr _ _ => true
  | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
  | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K
  | PSliceAt _ _ _ K => pctx_no_res K
  | PUniq _ K => pctx_no_res K
  | PResUniq _ _ => false
  end.
```

**`PctxNoRes`** — the first view step of the hole, if any, is a shared reference (`PctxNoRes K := pctx_no_res K`; the fold and unfold rules hold at such holes) *(typing/lpath.v:1288)*
```coq
Class PctxNoRes {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_no_res_holds : pctx_no_res K.
```

**`PctxOwnedPath`** — the hole is below owned pointers only *(typing/lpath.v:1299)*
```coq
Class PctxOwnedPath {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_owned_path : pctx_owned K.
```

**`PctxMovable`** — the hole is a position a sized leaf can be moved out of *(typing/lpath.v:1318)*
```coq
Class PctxMovable {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_movable_holds : pctx_movable K.
```

**`lty_wf_at`** — the well-formedness of a place type at a position *(typing/lty_wf.v:491)*
```coq
Definition lty_wf_at (s: wpos) {𝔄} (lt: lty 𝔄) : Prop := lty_wfg s lt.
```

**`lty_snode`** — the nodes of slice place types *(typing/lty_wf.v:113)*
```coq
Definition lty_snode {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | SliceLty _ | ArrayLty _ _ | ConcatLty _ _ _ | AsArrayLty _ _ _ _ | SliceAtLty _ _ _ => True
  | _ => False
  end.
```

**`lty_gok`** — the condition of a hole below an opened node (its byte observation) or not (its fold for the lenders) *(typing/lpath.v:5200)*
```coq
Definition lty_gok (b: bool) (k: ukind) {𝔄} (lt: lty 𝔄) : Prop :=
  if b then lty_uniq_bor_ok k lt else lty_uok k lt.
```

**`lty_rsshape`** — the shape of a resolved place type, through opened nodes *(typing/lpath.v:576)*
```coq
Fixpoint lty_rsshape {𝔄} (lt: lty 𝔄) : Prop :=
  match lt with
  | SliceLty _ | ArrayLty _ _ | SliceAtLty _ _ _ => True
  | ConcatLty lt1 lt2 _ => lty_rsshape lt1 ∧ lty_rsshape lt2
  | OpenedLty lt _ _ _ => lty_rsshape lt
  (* A part seen as an array. *)
  | AsArrayLty _ _ _ _ => True
  | _ => False
  end.
```

**`lty_resolve`** — the resolution of a place type *(typing/place_resolve.v:693)*
```coq
Definition lty_resolve `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt: lty 𝔄)
    (Φ: ~~𝔄 → proph_asn → Prop) : Prop := …
```

**`lty_rslv`** — the resolution of a place type, with the predicate on its value *(typing/place_resolve.v:1905)*
```coq
Definition lty_rslv `{!typeG Σ} {𝔄} (E: elctx) (L: llctx) (lt: lty 𝔄)
    (Φ: ~~𝔄 → blk_map → lpath → proph_asn → Prop) : Prop := …
```

**`fields_rslv_pred`** — the resolution of the fields of a struct, with a property for each field *(typing/place_resolve.v:2164)*
```coq
Fixpoint fields_rslv_pred {𝔄l} :
    plist (λ 𝔄, ~~𝔄 → proph_asn → Prop) 𝔄l → plist (~~) 𝔄l → proph_asn → Prop :=
  match 𝔄l with
  | [] => λ _ _ _, True
  | _ :: _ => λ '(Φ -:: Φl) '(x -:: xl) π, Φ x π ∧ fields_rslv_pred Φl xl π
  end.
```

**`fields_rslv_pred'`** — the resolution of the fields of a struct, field `j` at path `fcode j ++ q` *(typing/place_resolve.v:1928)*
```coq
Fixpoint fields_rslv_pred' {𝔄l} :
    plist (λ 𝔄, ~~𝔄 → blk_map → lpath → proph_asn → Prop) 𝔄l →
    plist (~~) 𝔄l → blk_map → lpath → nat → proph_asn → Prop :=
  match 𝔄l with
  | [] => λ _ _ _ _ _ _, True
  | _ :: _ => λ '(Φ -:: Φl) '(x -:: xl) ζm q j π,
      Φ x ζm (fcode j ++ q) π ∧ fields_rslv_pred' Φl xl ζm q (S j) π
  end.
```

**`struct_vpad_at`** — the padding bytes of a struct at a location *(typing/bytes_exact.v:94)*
```coq
Definition struct_vpad_at (L: struct_layout) (u: bool) (𝔄l: syn_typel) (pm: ptr_meta) (l: thin_ptr)
    (bs: list abyte) : iProp Σ :=
  (if u then
    pad_own_at l (mty_tfields (lm_vmty (syn_meta (gstructₛ L true 𝔄l)) pm))
      (mty_size (lm_vmty (syn_meta (gstructₛ L true 𝔄l)) pm)) bs ∗
    ⌜thin_ptr_aligned l (syn_align (gstructₛ L true 𝔄l))⌝
  else pad_own_at l (struct_fields L 𝔄l) (struct_size L 𝔄l) bs ∗
    ⌜thin_ptr_aligned l (syn_align (structₛ L 𝔄l))⌝)%I.
```

**`fields_shr_view`** — the shared views of the fields of a struct at their offsets *(typing/place_res_ops.v:2953)*
```coq
Fixpoint fields_shr_view (κ: lft) {𝔄l} (tyl: typel 𝔄l) (offsets: list nat) (d g: nat)
    (tid: thread_id) (l: thin_ptr) {struct tyl} : plist (~~) 𝔄l → iProp Σ :=
  match tyl in hlist _ 𝔄l return plist (~~) 𝔄l → iProp Σ with
  | +[] => λ _, True
  | ty +:: tyl' => λ xs,
      match offsets with
      | o :: offsets' => shr_view κ ty (phd xs) d g tid (l +ₗ o) ∗
          fields_shr_view κ tyl' offsets' d g tid l (ptl xs)
      | [] => False
      end
  end%I.
```

**`shr_view`** — the shared view of a value of a type at a location and lifetime *(typing/ltype.v:1248)*
```coq
Definition shr_view {𝔄} (κ: lft) (ty: type 𝔄) (y: ~~𝔄) (d g: nat) (tid: thread_id)
    (l: thin_ptr) : iProp Σ := …
```

**`ltype_vown`** — the interpretation of a place type, at a fat position or not *(typing/ltype.v:3996)*
```coq
Definition ltype_vown (v: bool) (k: bor_kind) {𝔄} (lt: lty 𝔄) (r: prfn 𝔄) (d g: nat)
    (tid: thread_id) (l: thin_ptr) : iProp Σ := …
```

#### Projections

**`proj_paths`** — the paths of the runtime indices of a projection *(typing/place_proj_base.v:107)*
```coq
Fixpoint proj_paths (pjs: list proj) : list path :=
  match pjs with
  | [] => []
  | PjIndex pi :: pjs => pi :: proj_paths pjs
  | _ :: pjs => proj_paths pjs
  end.
```

**`idx_vals`** — the values of the index paths *(typing/place_proj_base.v:115)*
```coq
Fixpoint idx_vals {n} : plist (~~) (replicate n (intₛ usize)) → list nat :=
  match n with
  | O => λ _, []
  | S n => λ zs, Z.to_nat (phd zs) :: idx_vals (ptl zs)
  end.
```

**`idx_models`** — the models of the index paths *(typing/place_proj_base.v:122)*
```coq
Fixpoint idx_models (pis: list path) : plist (~~) (replicate (length pis) (intₛ usize)) :=
  match pis with
  | [] => -[]
  | pi :: pis => Z.of_nat (px_len (VariableLength pi) 0) -:: idx_models pis
  end.
```

**`sub_len`** — the length of a sub-array of an array of length `n` *(typing/place_proj_base.v:100)*
```coq
Definition sub_len (n from to: nat) (fe: bool) : nat := if fe then n - from - to else to - from.
```

**`sub_wit`** — the witness of a sub-array context: the inhabitant at every element *(typing/place_proj_base.v:103)*
```coq
Definition sub_wit {𝔄} `{!Inhabited (~~𝔄)} (k: nat) : ~~(arrayₛ k 𝔄) :=
  preplicate (F:=~~) k inhabitant.
```

## Send, Sync, Copy

### Classes

The class definitions are not shown; their meaning: - `NoCell 𝔄`: the syntactic type contains no `PCell`, so its values are plain bytes. - `Sized 𝔄`: the syntactic type is sized (`syn_sized`: not a slice); solved by computation. - `Copy ty`: no cells, persistent ownership, and the sharing predicate guards the ownership (so a shared value can be copied out). - `Send ty`: ownership does not depend on the thread id. - `Sync ty`: ownership, persistent part and sharing predicate do not depend on the thread id. - `ResOwn ty`: the resolved ownership `ty_gho_res` equals the ownership (no `&uniq` reachable). - `GhostTrivial ty`: the ownership `ty_gho_own` holds of every value (no ghost state owned).

**Signatures**
```coq
(* typing/type.v:1070 *)
Class Sized (𝔄: syn_type) : Prop.
(* typing/type.v:1054 *)
Class NoCell (𝔄: syn_type) : Prop.
(* typing/type.v:1058 *)
Class NoCellL (𝔄l: list syn_type) : Prop.
(* typing/type.v:2108 *)
Class Copy `{!typeG Σ} {𝔄} (ty: type 𝔄).
(* typing/type.v:2136 *)
Class Send `{!typeG Σ} {𝔄} (ty: type 𝔄).
(* typing/type.v:2143 *)
Class Sync `{!typeG Σ} {𝔄} (ty: type 𝔄).
(* typing/type.v:2122 *)
Notation ListCopy := (TCHForall (λ 𝔄, @Copy _ _ 𝔄)).
(* typing/type.v:2141 *)
Notation ListSend := (TCHForall (λ 𝔄, @Send _ _ 𝔄)).
(* typing/type.v:2150 *)
Notation ListSync := (TCHForall (λ 𝔄, @Sync _ _ 𝔄)).
```

### Instances

**Copy**
```coq
Global Instance int_copy: Copy int.
Global Instance bool_copy: Copy bool_ty.
Global Instance unit_copy : Copy ().
Global Instance uninit_copy n a : Copy (↯{a} n).
Lemma shr_ty_copy {𝔄} κ (ty: type 𝔄) : Copy (&shr{κ} ty).
Global Instance struct_copy {𝔄l} L {u} (tyl: typel 𝔄l) :
  ListCopy tyl →
  Copy (gstruct_ty L u tyl).
Global Instance enum_copy {EL 𝔄l} (tyl: typel 𝔄l) :
  ListCopy tyl →
  Copy (enum_ty EL tyl).
Global Instance array_copy {𝔄} n `{!ArrayLen n} (ty: type 𝔄) :
  Copy ty →
  Copy (array_ty n ty).
Global Instance ghost_copy {𝔄} (ty : type 𝔄) : Copy (ghost_ty ty).
Global Instance tracked_copy {𝔄} (ty : type 𝔄) :
  Copy ty →
  Copy (tracked_ty ty).
Global Instance mod_ty_copy {𝔄 𝔅} `{!@Isoₛ 𝔄 𝔅 f fⁱ} `{!NoCell 𝔅} ty :
  Copy ty →
  Copy (<{f;fⁱ}> ty).
Global Instance fix_copy `{!NoCell 𝔄} :
  (∀`(!Copy ty), Copy (T ty)) →
  Copy (fix_ty T).
Global Instance ptr_copy: Copy ptr_ty.
Global Instance rptr_copy k : Copy (rptr_ty k).
Global Instance fn_ptr_copy {ℭ} (fty: type (exec_funₛ ℭ)) : Copy (fn_ptr_ty fty).
Global Instance vtable_ptr_copy {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw : Copy (vtable_ptr_ty Tr ty vw).
```

**Send**
```coq
Global Instance int_send: Send int.
Global Instance bool_send: Send bool_ty.
Global Instance unit_send : Send ().
Global Instance uninit_send lm : Send (uninit lm).
Global Instance own_ty_send {𝔄} n (ty: type 𝔄) :
  Send ty →
  Send (own_ty n ty).
Global Instance shr_send {𝔄} κ (ty: type 𝔄) :
  Sync ty →
  Send (&shr{κ} ty).
Global Instance uniq_send {𝔄} κ (ty: type 𝔄) :
  Send ty →
  Send (&uniq{κ} ty).
Global Instance struct_send {𝔄l} L {u} (tyl: typel 𝔄l) :
  ListSend tyl →
  Send (gstruct_ty L u tyl).
Global Instance enum_send {EL 𝔄l} (tyl: typel 𝔄l) :
  ListSend tyl →
  Send (enum_ty EL tyl).
Global Instance array_send {𝔄} n `{!ArrayLen n} (ty: type 𝔄) :
  Send ty →
  Send (array_ty n ty).
Global Instance slice_send {𝔄} (ty: type 𝔄) :
  Send ty →
  Send (slice_ty ty).
Global Instance fn_send {A 𝔄l 𝔅 ℭ} u (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) :
  Send (fn u fp spec).
Global Instance pcell_send lm : Send (pcell_ty lm).
Global Instance cell_points_to_send {𝔄} (ty: type 𝔄) :
  Send ty →
  Send (cell_points_to_ty ty).
Global Instance points_to_send {𝔄} (ty: type 𝔄) :
  Send ty →
  Send (points_to_ty ty).
Global Instance ptr_send: Send ptr_ty.
Global Instance rptr_send k : Send (rptr_ty k).
Global Instance fn_ptr_send {ℭ} (fty: type (exec_funₛ ℭ)) :
  Send fty →
  Send (fn_ptr_ty fty).
Global Instance ghost_send {𝔄} (ty : type 𝔄) : Send (ghost_ty ty).
Global Instance tracked_send {𝔄} (ty : type 𝔄) :
  Send ty →
  Send (tracked_ty ty).
Global Instance proph_ghost_send {𝔄} : Send (@proph_ghost_ty 𝔄).
Global Instance ra_send : Send ra_ty.
Global Instance mod_ty_send {𝔄 𝔅} `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty :
  Send ty →
  Send (<{f;fⁱ}> ty).
Global Instance fix_send :
  (∀`(!Send ty), Send (T ty)) →
  Send (fix_ty T).
Lemma atomic_inv_ty_send {𝔄 ℭ} (ty: type 𝔄) (pred: ~~𝔄 → ~~ℭ → proph_asn → Prop) :
  Send ty →
  Send (atomic_inv_ty ty pred).
Global Instance local_inv_ty_send {𝔄 ℭ} (ty: type 𝔄) (pred: ~~𝔄 → ~~ℭ → Prop) :
  Send ty →
  Send (local_inv_ty ty pred).
Global Instance join_handle_send {𝔄 ℭ} (spec: (~~ℭ) → pred' (~~𝔄)) (ty: type 𝔄) : Send (join_handle spec ty).
Global Instance vtable_ptr_send {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw : Send (vtable_ptr_ty Tr ty vw).
Global Instance dyn_send {𝔐} (Tr: trait_spec 𝔐) α mk :
  mk_send mk →
  Send (dyn_ty Tr α mk).
```

**Sync**
```coq
Global Instance int_sync: Sync int.
Global Instance bool_sync: Sync bool_ty.
Global Instance unit_sync : Sync ().
Global Instance uninit_sync lm : Sync (uninit lm).
Global Instance own_ty_sync {𝔄} n (ty: type 𝔄) :
  Sync ty →
  Sync (own_ty n ty).
Global Instance shr_sync {𝔄} κ (ty: type 𝔄) :
  Sync ty →
  Sync (&shr{κ} ty).
Global Instance uniq_sync {𝔄} κ (ty: type 𝔄) :
  Sync ty →
  Sync (&uniq{κ} ty).
Global Instance struct_sync {𝔄l} L {u} (tyl: typel 𝔄l) :
  ListSync tyl →
  Sync (gstruct_ty L u tyl).
Global Instance enum_sync {EL 𝔄l} (tyl: typel 𝔄l) :
  ListSync tyl →
  Sync (enum_ty EL tyl).
Global Instance array_sync {𝔄} n `{!ArrayLen n} (ty: type 𝔄) :
  Sync ty →
  Sync (array_ty n ty).
Global Instance slice_sync {𝔄} (ty: type 𝔄) :
  Sync ty →
  Sync (slice_ty ty).
Global Instance fn_sync {A 𝔄l 𝔅 ℭ} u (fp: A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) :
  Sync (fn u fp spec).
Global Instance pcell_sync lm : Sync (pcell_ty lm).
Global Instance cell_points_to_sync {𝔄} (ty: type 𝔄) :
  Sync ty →
  Sync (cell_points_to_ty ty).
Global Instance points_to_sync {𝔄} (ty: type 𝔄) :
  Sync ty →
  Sync (points_to_ty ty).
Global Instance rptr_sync k : Sync (rptr_ty k).
Global Instance fn_ptr_sync {ℭ} (fty: type (exec_funₛ ℭ)) :
  Send fty →
  Sync (fn_ptr_ty fty).
Global Instance ghost_sync {𝔄} (ty : type 𝔄) : Sync (ghost_ty ty).
Global Instance tracked_sync {𝔄} (ty : type 𝔄) :
  Sync ty →
  Sync (tracked_ty ty).
Global Instance proph_ghost_sync {𝔄} : Sync (@proph_ghost_ty 𝔄).
Global Instance ra_sync : Sync ra_ty.
Global Instance mod_ty_sync {𝔄 𝔅} `{!@Isoₛ 𝔄 𝔅 f fⁱ} ty :
  Sync ty →
  Sync (<{f;fⁱ}> ty).
Global Instance fix_sync :
  (∀`(!Sync ty), Sync (T ty)) →
  Sync (fix_ty T).
Lemma atomic_inv_ty_sync {𝔄 ℭ} (ty: type 𝔄) (pred: ~~𝔄 → ~~ℭ → proph_asn → Prop) :
  Send ty →
  Sync (atomic_inv_ty ty pred).
Global Instance join_handle_sync {𝔄 ℭ} (spec: (~~ℭ) → pred' (~~𝔄)) (ty: type 𝔄) : Sync (join_handle spec ty).
Global Instance vtable_ptr_sync {𝔐} (Tr: trait_spec 𝔐) {ℭ} (ty: type ℭ) vw : Sync (vtable_ptr_ty Tr ty vw).
Global Instance dyn_sync {𝔐} (Tr: trait_spec 𝔐) α mk :
  mk_sync mk →
  Sync (dyn_ty Tr α mk).
```

**GhostTrivial**
```coq
Global Instance int_ty_ghost_trivial it : GhostTrivial (int_ty it).
Global Instance bool_ghost_trivial: GhostTrivial bool_ty.
Global Instance unit_ghost_trivial : GhostTrivial ().
Global Instance ptr_ghost_trivial: GhostTrivial ptr_ty.
Global Instance struct_ghost_trivial {𝔄l} L {u} (tyl: typel 𝔄l) :
  TCHForall (λ 𝔄, @GhostTrivial _ _ 𝔄) tyl →
  GhostTrivial (gstruct_ty L u tyl).
```

## Soundness

**`main_type`** — the type of `main`: a function with trivial pre/postcondition *(typing/soundness.v:45)*
```coq
Definition main_type `{!typeG Σ} :=
  (fn(∅) → unit_ty)%T (λ (_: ~~()), (λ post _ '-[], λ mask π, ∀ x, post x mask π)).
```

**`type_soundness`** — a well-typed `main` runs without data races or getting stuck *(typing/soundness.v:48)*
```coq
Theorem type_soundness `{!typePreG Σ} (main : val) σ t c :
  (∀ `{!typeG Σ}, typed_val main main_type c) →
  rtc erased_step ([main [exit_cont; exit_cont]%E], (State ∅ false ∅ ∅)) (t, σ) →
  nonracing_threadpool t σ ∧ (∀ e, e ∈ t → is_Some (to_val e) ∨ reducible e σ).
```

**`type_soundness_closed`** — the same, instantiated at the concrete `typeΣ` *(typing/soundness.v:100)*
```coq
Theorem type_soundness_closed (main : val) σ t c :
  (∀ `{!typeG typeΣ}, typed_val main main_type c) →
  rtc erased_step ([main [exit_cont; exit_cont]%E], (State ∅ false ∅ ∅)) (t, σ) →
  nonracing_threadpool t σ ∧ (∀ e, e ∈ t → is_Some (to_val e) ∨ reducible e σ).
```

**`type_soundness_machine`** — on the machine, which stops at `Abort`: a run ends only by termination or an abort, never by UB *(typing/soundness.v:113)*
```coq
Theorem type_soundness_machine `{!typePreG Σ} (main : val) σ t c :
  (∀ `{!typeG Σ}, typed_val main main_type c) →
  rtc machine_step ([main [exit_cont; exit_cont]%E], (State ∅ false ∅ ∅)) (t, σ) →
  nonracing_threadpool t σ ∧
    ((∀ e, e ∈ t → is_Some (to_val e)) ∨ aborted_cfg t ∨ ∃ ρ, machine_step (t, σ) ρ).
```

**`type_soundness_machine_closed`** — the same, instantiated at the concrete `typeΣ` *(typing/soundness.v:124)*
```coq
Theorem type_soundness_machine_closed (main : val) σ t c :
  (∀ `{!typeG typeΣ}, typed_val main main_type c) →
  rtc machine_step ([main [exit_cont; exit_cont]%E], (State ∅ false ∅ ∅)) (t, σ) →
  nonracing_threadpool t σ ∧
    ((∀ e, e ∈ t → is_Some (to_val e)) ∨ aborted_cfg t ∨ ∃ ρ, machine_step (t, σ) ρ).
```

### Definitions used by the statements

Definitions that the statements above refer to, in full (the interface closure, `tools/interface/closure_check.py`).

#### Soundness

**`typeΣ`** — the global ghost state of the type system *(typing/soundness.v:26)*
```coq
Definition typeΣ : gFunctors := …
```

**`typePreG`** — the ghost state of the type system, before initialization *(typing/soundness.v:12)*
```coq
Class typePreG Σ := …
```

**`lrustGpreS`** — the ghost state of the language, before initialization *(lang/adequacy.v:12)*
```coq
Class lrustGpreS Σ := …
```

**`lrustGS`** — the ghost state of the language *(lang/lifting.v:15)*
```coq
Class lrustGS Σ := …
```

**`time_ctx`** — the invariant of the time receipts *(lang/time.v:113)*
```coq
Definition time_ctx `{!invGS Σ} : iProp Σ := …
```

**`nonracing_threadpool`** — no two threads of the pool race on a location *(lang/races.v:90)*
```coq
Definition nonracing_threadpool (el : list expr) (σ : state) : Prop := …
```

**`exit_cont`** — the continuation that ends the program *(typing/soundness.v:42)*
```coq
Definition exit_cont : val := λ: [<>], #☠.
```

**`llctx_interp`** — the interpretation of a local lifetime context *(typing/lft_contexts.v:62)*
```coq
Definition llctx_interp (L : llctx) : iProp Σ := …
```

**`elctx_interp`** — the interpretation of an external lifetime context *(typing/lft_contexts.v:34)*
```coq
Notation elctx_interp := (big_sepL (λ _, elctx_elt_interp)).
```

**`tctx_interp`** — the interpretation of a type context *(typing/type_context.v:113)*
```coq
Notation tctx_interp tid :=
  (big_sepHL_1 (λ 𝔄 t x, tctx_elt_interp (𝔄:=𝔄) tid t x)).
```

## Status

- Generated by `tools/interface/gen_interface.py` from `tools/interface/setup.txt` and `tools/interface/manifest.txt`; regenerate with `make interface` after a full build. Do not edit by hand. Statements and definitions are quoted from the sources (lemmas without their proofs; type definitions by their header only), so the `Context` of the enclosing section (`Σ`, `typeG Σ`, …) is not shown; locations come from Coq's `Locate`, the axioms from `Print Assumptions`. Locations are relative to `src/lambda_verus/`. This version has no links; `design_docs/interface.html` is the same report with the names linked to their entries.
- Generated: 2027-01-02; branch `slice-leftovers-11`, HEAD `d86db771 Merge branch 'slice-leftovers-10': vexcl example 2 (pick_at, slice element); partial exchange at a union node and the array-slice absorb/focus/unfocus below union fields (internal) (2027-01-02)`.
- VerusBelt sources (`src/lambda_verus`): 370 files (152 examples), 224004 lines, 8737 lemmas/theorems, 0 `Admitted`.
- This report: 1607 items in 5 sections.
- Axioms (`Print Assumptions` of the 381 checked theorems together): `functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq` and `Classical_Prop.classic`.
