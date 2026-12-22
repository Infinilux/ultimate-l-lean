import UltimateL_CapturePrograms

namespace UltimateL.CaptureModel


open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω A W c R E n F r i j b d y z f g q t l m G S B X Y T : M.Domain}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

variable (Z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP Z)

variable {a : Nat}

variable {H U D θ : M.Domain}

/-- Every internally finite prefix of an assignment into H is an
element of H. The assignment itself may have domain ω and need not
belong to the rank. -/
theorem tuple_in_hull (hw : M.IsOmega ω) (wa : M.mem ω A)
    (rank : V_d J θ A) (lim : M.IsLimitOrdinal θ)
    (eh : Elem M rd(W) A H) (fn : M.IsSetFunctionFromTo J f ω H) (bw : M.mem b ω) :
    ∃ q, M.mem q H ∧ M.IsSetFunction J q ∧ TupleRead J b q f := by
  obtain ⟨q,hq⟩ := ZF.exists_restriction Z J f b
  have dom (i) (ib : M.mem i b) : ∃ x, M.mem x H ∧ M.PairMember J i x q := by
    obtain ⟨x,xh,ix⟩ := fn.2.2 _ (hw.transitive (ZF.modelsKP Z) _ bw i ib)
    exact ⟨x,xh,(hq.2 _ _).mpr ⟨ib,ix⟩⟩
  have qn : M.IsSetFunctionFromTo J q b H := by
    refine ⟨⟨hq.1,fun i x y a b => fn.1.2 i x y ((hq.2 _ _).mp a).2
      ((hq.2 _ _).mp b).2⟩,?_,dom⟩
    intro i
    exact ⟨fun ib => (dom _ ib).elim fun x h => ⟨x,h.2⟩,
      fun ⟨_,ix⟩ => ((hq.2 _ _).mp ix).1⟩
  obtain ⟨_,_,_,qa⟩ := ZF.v_finite_function_l Z hw lim rank wa bw (qn.mono_target_l J eh.1)
  exact ⟨q,internal_tuple_mem Z hw rank eh qa bw qn,qn.1,
    fun i ib x ix => (hq.2 i x).mpr ⟨ib,ix⟩⟩

/-- An externally elementary graph hull reflects a two-input query on
an arbitrary member q if X reflects arbitrary internal programs. There
is no unique-witness assumption on the query. -/
theorem hull_query (hw : M.IsOmega ω) (rank : V_d J θ A) (lim : M.IsLimitOrdinal θ)
    (pred : Spred_d J c A W R) (ex : InternalElem J ω A W X) (win : Windows M X A A)
    (ya : Sub M Y A) (values : ∀ U, M.IsUnionOfTwo U X Y → ∀ z,
      definableIn M rd(W) A U z → M.mem z A ∧ GraphValue A X Y z)
    (un : M.IsUnionOfTwo U X Y) (dcl : Dcl M rd(W) A U H) (eh : Elem M rd(W) A H)
    {P : M.Domain → M.Domain → Prop} (L : Idf_base_m J)
    (lw : L.ω = ω) (la : L.X = A) (lr : L.R = R) (read : L.reads P)
    (qh : M.mem q H) (za : M.mem z A) (hit : P z q) :
    ∃ y, M.mem y H ∧ P y q := by
  have tr := v_transitive_l J rank
  have ex' := ex.external J Z hw tr
  have base := dcl.base (show Sub M U A from
    fun x xu => ((un x).mp xu).elim (ex'.1 x) (ya x))
  obtain ⟨_,g,gx,t,ty,tq,uniq⟩ := values U un q ((dcl q).mp qh)
  obtain ⟨p,hp⟩ := (J).total t z
  have pa := ZF.v_kpair_mem_l Z lim rank (ya t ty) za hp
  obtain ⟨D,dx,pd,_⟩ := win p pa
  have cert : ∃ w, M.mem w X ∧ Slice A P w g D := by
    have lp : Spred_d J c L.X W L.R := by rw [la,lr]; exact pred
    have lx : InternalElem J L.ω L.X W X := by rw [la,lw]; exact ex
    have lv : V_d J θ L.X := by rw [la]; exact rank
    rw [← la]
    exact slice_mem Z L lp lv lx read gx dx
  obtain ⟨w,wx,slice⟩ := cert
  have pw := (slice p pa).mpr ⟨pd,t,ya _ ty,z,za,q,eh.1 _ qh,hp,tq,hit⟩
  have th := base t ((un t).mpr (.inr ty))
  have wh := base w ((un w).mpr (.inl wx))
  have sat := (edgeSat (r := rd(W)) (ZF.modelsKP Z) tr (ya t ty) (ex'.1 w wx) za).mpr
    ⟨p,hp,pw⟩
  obtain ⟨y,yh,hy⟩ := (tarskiVaught M _ A H eh.1).mp eh edgeF (push t (fun _ => w))
    (push_mem th (fun _ => wh)) ⟨z,za,sat⟩
  obtain ⟨p',pair',pw'⟩ := (edgeSat (ZF.modelsKP Z) tr (ya t ty) (ex'.1 w wx) (eh.1 y yh)).mp hy
  obtain ⟨_,t',_,v,_,q',qa,hp',tq',ok⟩ := (slice p' (tr w (ex'.1 w wx) p' pw')).mp pw'
  obtain ⟨rfl,rfl⟩ := (J).injective pair' hp'
  exact ⟨y,yh,uniq q' qa tq' ▸ ok⟩

/-- Internal elementary closure of the standard definable hull. An
arbitrary formula code is compressed to a query whose second argument
is a tuple belonging to H; one ordinary graph from X then suffices to
pull the witness back to H. -/
theorem internal_dcl (hw : M.IsOmega ω) (wa : M.mem ω A)
    (rank : V_d J θ A) (lim : M.IsLimitOrdinal θ)
    (ex : InternalElem J ω A W X) (win : Windows M X A A)
    (ya : Sub M Y A) (ne : ∃ t, M.mem t Y) (values : ∀ U, M.IsUnionOfTwo U X Y → ∀ z,
      definableIn M rd(W) A U z → M.mem z A ∧ GraphValue A X Y z)
    (un : M.IsUnionOfTwo U X Y) (dcl : Dcl M rd(W) A U H) (eh : Elem M rd(W) A H) :
    InternalElem J ω A W H := by
  obtain ⟨c,R,d,S,pred,sub,el⟩ := ex
  have ex : InternalElem J ω A W X := ⟨c,R,d,S,pred,sub,el⟩
  have ua : Sub M U A := fun x h => ((un x).mp h).elim (sub.subset x) (ya x)
  obtain ⟨t,ty⟩ := ne
  obtain ⟨e,T,sh⟩ := smdl_substructure_l J Z pred.1 eh.1
    ⟨t,dcl.base ua t ((un t).mpr (.inr ty))⟩
  obtain ⟨C,hC⟩ := scode_exists_l J Z hw
  obtain ⟨E,space⟩ := ZF.exists_functionSpace Z J ω A
  have tr := v_transitive_l J rank
  refine ⟨c,R,e,T,pred,sh,selem_of_tv_l J Z sh hC ?_⟩
  rintro a i f ac iw fn ⟨x,g,xa,upd,sat⟩
  obtain ⟨n,F,r,code⟩ := (hC a).mp ac
  obtain ⟨b,bw,bound⟩ := sbound_exists_l J Z hw code.2.1
  obtain ⟨q,qh,qn,read⟩ := tuple_in_hull Z hw wa rank lim eh fn bw
  obtain ⟨L,lw,la,lr,_,query⟩ := compile_query Z hw (tr _ wa) tr pred space code.2.1 code.2.2 iw bw bound
  have test {y} (ya : M.mem y A) := query_iff J Z (R := R) (hw.transitive (ZF.modelsKP Z) _ bw)
    space code.2.1 code.2.2 bound iw ya ((space f).mpr (fn.mono_target_l J eh.1)) read qn
  have hit := (test xa).mpr ⟨g,upd,(satisfies_decode_l J Z.1 pred.1 code space).mp sat⟩
  obtain ⟨y,yh,ok⟩ := hull_query Z hw rank lim pred ex win ya values un dcl eh
    L lw la lr query qh xa hit
  obtain ⟨h,up,yes⟩ := (test (eh.1 _ yh)).mp ok
  exact ⟨y,h,yh,up,(satisfies_decode_l J Z.1 pred.1 code space).mpr yes⟩


variable (C : M.Models ZFC) {k : Kind} {δ : M.Domain} {names : List M.Domain}
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem internal_graph_hull_of_values (hw : M.IsOmega ω) (wa : M.mem ω A)
    (above : M.mem ω δ) (card : M.IsCardinal I₀ δ)
    (rank : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (rel : M.IsSetRelationOn I₀ W A) (wo : M.IsSetCodedWellOrder I₀ W A)
    (hx : InternalCond I₀ k ω δ A W names X)
    (sy : Small I₀ k ω δ Y) (ya : Sub M Y A) (ne : ∃ t, M.mem t Y)
    (values : ∀ U, M.IsUnionOfTwo U X Y → ∀ z,
      definableIn M rd(W) A U z → M.mem z A ∧ GraphValue A X Y z) (win : Windows M X A A) :
    ∃ U H, M.IsUnionOfTwo U X Y ∧ Dcl M rd(W) A U H ∧ Sub M X H ∧ Sub M Y H ∧
      InternalCond I₀ k ω δ A W names H := by
  let zf := ZFC.models_zf_l C
  have tr := v_transitive_l I₀ rank
  have ex := hx.1.external I₀ zf hw tr
  have wa' := relation_subset zf lim rank rel
  obtain ⟨U,un⟩ := KP.exists_unionOfTwo (ZF.modelsKP zf) X Y
  have ua : Sub M U A := fun x h => ((un x).mp h).elim (ex.1 x) (ya x)
  obtainₛ H, h := ⟪z ∈ A | GraphValue(A,X,Y,z)⟫ using I₀
  have d : Dcl M rd(W) A U H := by
    refine fun z => (h z).trans ⟨?_,values U un z⟩
    exact fun t => graphValue_definable (ZF.modelsKP zf) tr ex.1 ya un t.1 t.2
  have xh : Sub M X H := fun v hv => d.base ua _ ((un _).mpr (Or.inl hv))
  have yh : Sub M Y H := fun v hv => d.base ua _ ((un _).mpr (Or.inr hv))
  obtain ⟨_,_,_,_,sk,_⟩ := skolem_exists I₀ C hw tr ⟨ω,wa⟩ wa'
  obtain ⟨P,seed,cond⟩ := sk.seed C hw above card (names := names) ⟨ex,hx.2⟩ sy ya
  have up : Sub M U P := fun v hv => ((un v).mp hv).elim (seed.1 v) (seed.2.1 v)
  exact ⟨U,H,un,d,xh,yh,internal_dcl zf hw wa rank lim hx.1 win ya ne values un d
    (d.elementary zf wo),fun v hv => xh v (hx.2.1 v hv),cond.2.2.mono zf (d.minimal cond.1 up)⟩

theorem internal_graph_hull (hw : M.IsOmega ω) (wa : M.mem ω A)
    (above : M.mem ω δ) (card : M.IsCardinal I₀ δ)
    (rank : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (rel : M.IsSetRelationOn I₀ W A) (wo : M.IsSetCodedWellOrder I₀ W A)
    (hx : InternalCond I₀ k ω δ A W names X)
    (sy : Small I₀ k ω δ Y) (ya : Sub M Y A) (ne : ∃ t, M.mem t Y)
    (pair : PairClosed M Y) (win : Windows M X A A) :
    ∃ U H, M.IsUnionOfTwo U X Y ∧ Dcl M rd(W) A U H ∧ Sub M X H ∧ Sub M Y H ∧
      InternalCond I₀ k ω δ A W names H := by
  let zf := ZFC.models_zf_l C
  have ex := hx.1.external I₀ zf hw (v_transitive_l I₀ rank)
  exact internal_graph_hull_of_values C hw wa above card rank lim rel wo hx sy ya ne
    (fun _ un _ => definable_graphValue zf rank lim ex ya ne pair un win) win

end UltimateL.CaptureModel
