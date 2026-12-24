import UltimateL_WoodinGHLarsonDigitSeparation

/-! The same degree measure transfers opposition for an absent digit.
A minimum actual address chooses the strengthening, and countable
completeness chooses a constant opposing natural value. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhLarsonOppEq / ghLarsonOppEq_m (a b) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

set_option maxHeartbeats 1300000 in
include Z in
theorem gh_larson_quotient_digit_separation
    {w T D U W V κ z H X q G L Good F pc bc oc hc P I Q B τ W' : M.Domain}
    (hw : M.IsOmega w)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (ords : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (qdata : GhVarOrdinalAddress Z D U κ H X q)
    (fns : ∀ f, M.mem f H → Fn0_d D κ f)
    (admit : ∀ f, Fn0_d D κ f → GhVarAddressEvery (M:=M) D V f → M.mem f H)
    (atom : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g))
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (code : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W')
    (shape : GhLarsonForcingShape w X P Q B τ)
    (good : M.mem Good U)
    (opp : ∀ d, M.mem d Good → ∀ Y, Rd_entry_d d Y V →
      GhLarsonLocalDigitSeparation w F L d Y pc oc) :
    GhLarsonDigitSeparation w P Q τ := by
  let base := ultra.1.base_l
  let sym := GhLarsonAtomLabels.ordinal_symbols Z S
  obtain ⟨z0,_,zw⟩ := hw.1.1
  obtainₛ Pow,pow := ⟪𝒫(D)⟫
  obtainₛ Ww,ww := ⟪{w}⟫
  obtainₛ Vw,vw,vread := ⟪D ↦ w⟫ using J via ((ww w).mpr rfl)
  have wb : GhVarAddressBound (M:=M) D Ww Vw w z0 := by
    refine ⟨fn0_of_function_l K vw,zw,?_,?_⟩
    · intro d Y dY x xy
      exact ((vread d Y).mp dY).2 ▸ xy
    · intro d Y dY
      exact ((vread d Y).mp dY).2.symm ▸ zw
  have wo : ∀ d Y, Rd_entry_d d Y Vw → M.IsOrdinal Y :=
    fun d Y dY => ((vread d Y).mp dY).2.symm ▸ hw.isOrdinal K
  obtainₛ Z0,zr := ⟪D ∪ κ⟫
  obtainₛ Z1,zn := ⟪D ∪ w⟫
  intro p n m pp nw mw no
  obtain ⟨px,p'⟩ := (code.conditions p).mp pp
  obtain ⟨f,fh,fp⟩ := qdata.onto p px
  obtain ⟨t,k,tp,kw,tk⟩ := sym.digit n m nw mw
  obtainₛ A,ar := ⟪d ∈ D | GhVarAtomAt(L,k,f,f,d)⟫
  obtainₛ A',arn := ⟪d ∈ D | d ∉ A⟫
  have negative : M.mem A' U := by
    rcases FilterZF.maximal_decides_d K pow ultra (fun d da => ((ar d).mp da).1) arn with pos|neg
    · exact (no ((GhLarsonDecodedAtoms.read_digit Z code S.fn px nw mw tp tk).mpr
        ((atom k kw f f p p fp fp).mpr ⟨A,pos,fun d da => ((ar d).mp da).2⟩))).elim
    · exact neg
  obtain ⟨B0,bu,br⟩ := (atom pc sym.p f f p p fp fp).mp p'
  obtain ⟨D0,du,db,dg⟩ := base.meet B0 Good bu good
  obtain ⟨C,cu,cd,cn⟩ := base.meet D0 A' du negative
  obtainₛ R,rr,read := ⟪d,r ∈ Z0 | ∃ p, rd_entry0_sat_l(d,p,f) ∧
    GhSliceLocalRel(L,d,oc,r,p) ∧ GhLarsonDigitOther(w,F,L,d,r,n,m)⟫ using J
  obtain ⟨g,gf,all,gw⟩ := gh_var_witness_on_large Z base bounds ords (T:=R) cu (by
    intro d dc
    have dd := base.bounds C cu d dc
    have gd := dg d (cd d dc)
    obtain ⟨p,p',dp,dp',pf⟩ := br d (db d (cd d dc))
    obtain rfl := (fn0_function_l K (fns f fh)).1.2 d p p' dp dp'
    have noBit : ¬GhSliceLocalRel L d k p p := fun l =>
      ((arn d).mp (cn d dc)).2 ((ar d).mpr ⟨dd,p,p,dp,dp,l⟩)
    obtain ⟨Y,_,dY⟩ := bounds.functions.2.1 d dd
    obtain ⟨r,rY,rp,opp'⟩ := opp d gd Y dY p n m k nw mw ⟨t,tp,tk⟩ pf noBit
    exact ⟨r,Y,dY,rY,(read d r).mpr ⟨(zr d).mpr (.inl dd),
      (zr r).mpr (.inr (bounds.bound d Y dY r rY)),p,dp,rp,opp'⟩⟩)
  obtain ⟨r,rx,gr⟩ := qdata.function.2.2 g (admit g gf all)
  have local' d (dc : M.mem d C) : ∃ u v, Rd_entry_d d u g ∧ Rd_entry_d d v f ∧
    GhSliceLocalRel L d oc u v ∧ GhLarsonDigitOther w F L d u n m := by
    obtain ⟨u,dg,⟨⟨_,_,_,uR⟩,_⟩⟩ := gw d dc
    obtain ⟨_,_,v,df,uv,tag⟩ := (read d u).mp uR
    exact ⟨u,v,dg,df,uv,tag⟩
  have rp : Rd_entry_d r p Q := (code.order r p).mpr ⟨rx,px,
    (atom oc sym.o g f r p gr fp).mpr ⟨C,cu,fun d dc => by
      obtain ⟨u,v,dg,df,uv,_⟩ := local' d dc; exact ⟨u,v,dg,df,uv⟩⟩⟩
  obtainₛ N,nr,nread := ⟪d,b ∈ Z1 | ¬ GhLarsonOppEq(b,m) ∧
    ∃ u, rd_entry0_sat_l(d,u,g) ∧ GhLarsonDigitAtom(w,F,L,d,u,n,b)⟫ using J
  obtain ⟨h,hf,_,hwit⟩ := gh_var_witness_on_large Z base wb wo (T:=N) cu (by
    intro d dc
    have dd := base.bounds C cu d dc
    obtain ⟨u,_,dg,_,_,other⟩ := local' d dc
    obtain ⟨b,bw,ne,hb⟩ := other
    exact ⟨b,w,(vread d w).mpr ⟨dd,rfl⟩,bw,(nread d b).mpr ⟨(zn d).mpr (.inl dd),
      (zn b).mpr (.inr bw),ne,u,dg,hb⟩⟩)
  obtain ⟨b,B',bw,bu',fib⟩ := gh_larson_countable_fibre Z pow ultra cc (fn0_function_l K hf)
  obtain ⟨C',cu',cc',cb'⟩ := base.meet C B' cu bu'
  obtain ⟨t',k',t'pair,k'w,t'k⟩ := sym.digit n b nw bw
  have fixed d (dc : M.mem d C') : b ≠ m ∧ ∃ u, Rd_entry_d d u g ∧ GhSliceLocalRel L d k' u u := by
    obtain ⟨v,dv,⟨⟨_,_,_,nv⟩,_⟩⟩ := hwit d (cc' d dc)
    have eq := (fn0_function_l K hf).1.2 d v b dv ((fib d).mp (cb' d dc)).2
    obtain ⟨_,_,ne,u,dg,j,_,lab,tag⟩ := (nread d b).mp (eq ▸ nv)
    have e := GhLarsonAtomLabels.digit_functional Z S lab ⟨t',t'pair,t'k⟩
    exact ⟨ne,u,dg,e ▸ tag⟩
  obtain ⟨d,dc⟩ := ultra.2.1 C' cu'
  refine ⟨r,(shape.orderBound r p rp).1,rp,b,bw,(fixed d dc).1,?_⟩
  refine (GhLarsonDecodedAtoms.read_digit Z code S.fn rx nw bw t'pair t'k).mpr
    ((atom k' k'w g g r r gr gr).mpr ⟨C',cu',fun d dc => ?_⟩)
  obtain ⟨u,dg,tag⟩ := (fixed d dc).2
  exact ⟨u,u,dg,dg,tag⟩

#print axioms gh_larson_quotient_digit_separation
end UltimateL.Intro.RankMarker
