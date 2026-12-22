import UltimateL_GroundBranchTransfer
import UltimateL_SteelHomogeneous
import UltimateL_MatchComparison
import UltimateL_OriginalMaximalityWiring

/-! # From grounded UB representations to the comparison in Poveda §3.7

Given a real-matching collapse, transport an actual represented subset
and its cofinal completeness witnesses. This is a comparison theorem,
not a construction of the real-matching collapse or a representation
production or soundness theorem.
-/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v

section Helpers
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Pad a family along an injection into one of the ordinal indices
covered by the measure's completeness. -/
theorem completeOn_of_ed_complete {κ X μ α T i : M.Domain} (small : M.mem α κ)
    (inj : M.IsSetInjectionFromTo I i T α)
    (ultra : FilterZF.Maximal_d (ℳ := M) X μ) (hc : Ed_complete_d κ X μ) :
    CompleteOn (M:=M) T μ := by
  intro F fF
  obtainₛ (point) H, hH, law := ⟪n ∈ α ↦ Y ∈ μ |
    (∃ t ∈ T, rd_entry0_sat_l(t,n,i) ∧ rd_entry0_sat_l(t,Y,F)) ∨
    ((∀ t ∈ T, ¬ rd_entry0_sat_l(t,n,i)) ∧ Y = X)⟫ using I
  case value =>
    intro n hn
    by_cases h : ∃ t, M.mem t T ∧ Rd_entry_d t n i
    · obtain ⟨t,ht,ti⟩ := h
      obtain ⟨Y,hY,tY⟩ := fF.2.1 t ht
      refine ⟨Y,hY,.inl ⟨t,ht,ti,tY⟩,?_⟩
      rintro Y' (⟨t',ht',ti',tY'⟩ | ⟨no,_⟩)
      · exact unique_edge fF tY ((inj.2 t' t n ti' ti) ▸ tY')
      · exact (no t ht ti).elim
    · refine ⟨X,ultra.1.2.1,.inr ⟨fun t ht ti => h ⟨t,ht,ti⟩,rfl⟩,?_⟩
      rintro Y' (⟨t,ht,ti,_⟩ | ⟨_,hY'⟩)
      · exact (h ⟨t,ht,ti⟩).elim
      · exact hY'.symm
  obtain ⟨A,hA,read⟩ := hc α small H (fn0_of_function_l (ZF.modelsKP Z) hH)
  refine ⟨A,hA,fun t Y tY z hz => ?_⟩
  have ht := (fF.bound_l tY).1
  obtain ⟨n,hn,tn⟩ := inj.1.2.2 t ht
  exact ((read z).mp hz).2 n hn Y (fF.bound_l tY).2
    ((law n Y).mpr ⟨hn,.inl ⟨t,ht,tn,tY⟩⟩)

include Z in
/-- Checked labels still list exactly the finite words on the target's
internal ω: a full embedding preserves the whole finite sequence space. -/
theorem Labels.image_full {N : Structure.{v}} (ZN : N.Models ZF) (e : FullMap M N)
    {w Q : M.Domain} (hw : M.IsOmega w) (lab : Labels (M:=M) w Q) :
    Labels (M:=N) (e.map w) (e.map Q) := by
  obtain ⟨⟨L,ql⟩,labels,unique⟩ := lab
  let J := kp_pair_l (ZF.modelsKP ZN)
  have qw := (fe_fn_image_l Z.1 ZN.1 e.map e.inj e.full _ _ _).mp ql
  have ew := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZN) hw
  obtain ⟨F,space⟩ := ZF.fseq_space_exists_l I Z hw w
  have space' := image_fseq_l Z ZN e.map e.inj e.full hw ew space
  refine ⟨⟨e.map L,qw⟩,fun s => ⟨?_,?_⟩,?_⟩
  · rintro ⟨k,hk,fn⟩
    obtain ⟨s₀,hs,rfl⟩ := (e.full F s).mp ((space' s).mpr ⟨k,hk,fn0_function_l (ZF.modelsKP ZN) fn⟩)
    obtain ⟨k₀,hk₀,fs₀⟩ := (space s₀).mp hs
    obtain ⟨n,hn,nq⟩ := (labels s₀).mp ⟨k₀,hk₀,fn0_of_function_l (ZF.modelsKP Z) fs₀⟩
    exact ⟨e.map n,e.mem.mpr hn,mapped_edge e nq⟩
  · rintro ⟨n,hn,nq⟩
    obtain ⟨n₀,hn₀,rfl⟩ := (e.full w n).mp hn
    obtain ⟨s₀,ns,rfl⟩ := read_edge e ql nq
    obtain ⟨k,hk,fn⟩ := (labels s₀).mpr ⟨n₀,hn₀,ns⟩
    exact ⟨e.map k,e.mem.mpr hk,(fe_fn_image_l Z.1 ZN.1 e.map e.inj e.full _ _ _).mp fn⟩
  · intro n m s h₁ h₂
    obtain ⟨n₀,_,rfl⟩ := (e.full w n).mp (qw.bound_l h₁).1
    obtain ⟨m₀,_,rfl⟩ := (e.full w m).mp (qw.bound_l h₂).1
    obtain ⟨s₀,ns,rfl⟩ := read_edge e ql h₁
    have h := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mpr h₂
    exact congrArg e.map (unique n₀ m₀ s₀ ns h)

end Helpers


section Representation
variable {M A : Structure.{u}}

/-- One actual homogeneous representation based on ground measures. The
measure sequence is an internal graph in the extension; its entries are
canonical lifts of the displayed ground measures. -/
def GroundedRepresentation (a : FullMap M A) (w κ : M.Domain) (R S : A.Domain) : Prop :=
  let idx := {n : M.Domain // M.mem n w}
  ∃ (X Q p : M.Domain) (B F : A.Domain)
      (μ : idx → M.Domain) (ν : idx → A.Domain),
    Labels (M:=M) w Q ∧ Fn0_d (M:=M) X X p ∧ Fn0_d (M:=A) (a.map w) B F ∧
    (∀ n, Rd_entry_d (M:=A) (a.map n.val) (ν n) F) ∧
    (∀ n, FilterZF.Maximal_d (ℳ:=M) X (μ n) ∧ Ed_complete_d κ X (μ n)) ∧
    (∀ n, GroundGenerated a X (μ n) (ν n)) ∧
    (∀ x, A.mem x R → ∀ n m, Step (a.map Q) x (a.map n.val) (a.map m.val) →
      Projects (ν n) (ν m) (a.map p)) ∧
    ∀ x, A.mem x R → (A.mem x S ↔ ¬ BadBranch (a.map w) (a.map X) (a.map Q) (a.map p) F x)

/-- Production only on the source side, at arbitrarily high checked
bounds; no agreement, target row, or target UB set is an assumption. -/
def CofinalGrounded (a : FullMap M A) (w floor : M.Domain) (R : A.Domain) : Prop :=
  ∀ S, A.MemberSubset S R → UniversalBaire (M:=A) (a.map w) R S →
    ∀ α, M.IsOrdinal α → ∃ κ, M.mem floor κ ∧ M.mem α κ ∧ GroundedRepresentation a w κ R S
end Representation

section Matched
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U P' U' w floor : M.Domain} {G G' : M.Domain → Prop}
    (o : Cond_order_d M P U P) (g : Generic_d M P U P G)
    (o' : Cond_order_d M P' U' P') (g' : Generic_d M P' U' P' G')
local_alias "A" => extension_l M Z P U P G
local_alias "B" => extension_l M Z P' U' P' G'
local_alias "ZA" => preserves_zf_l o Z g
local_alias "ZB" => preserves_zf_l o' Z g'
local_alias "IA" => kp_pair_l (ZF.modelsKP ZA)
local_alias "IB" => kp_pair_l (ZF.modelsKP ZB)
variable (a : FullMap M A) (b : FullMap M B)
    (groundA : ∀ x, Gval_d M P U P G x (a.map x))
    (groundB : ∀ x, Gval_d M P' U' P' G' x (b.map x))
    {D : Structure.{u}} (ZD : D.Models ZF) (e : FullMap A D) (f : FullMap B D)
    (align : ∀ x, e.map (a.map x) = f.map (b.map x))
    (rows : ∀ (S : M.Domain) (q : D.Domain),
      (∃ t, Fn0_d (a.map w) (a.map S) t ∧ e.map t = q) ↔
      (∃ t, Fn0_d (b.map w) (b.map S) t ∧ f.map t = q))
    (hw : M.IsOmega w) {RA : A.Domain} {RB : B.Domain}
    (sameR : e.map RA = f.map RB)
    (sizeA : M.CardinalLessOrEqual I P floor) (sizeB : M.CardinalLessOrEqual I P' floor)

include o g o' g' groundA groundB ZD align rows hw sameR sizeA sizeB in
/-- Transfer one represented set and all the completeness tests covered
by this ordinal bound. The target set is actually separated from R. -/
theorem transfer_grounded_representation {κ : M.Domain} (small : M.mem floor κ)
    {S : A.Domain} (sub : A.MemberSubset S RA) (rep : GroundedRepresentation a w κ RA S) :
    ∃ T, B.MemberSubset T RB ∧ e.map S = f.map T ∧
      ∀ V, (∃ α, M.mem α κ ∧ B.CardinalLessOrEqual IB V (b.map α)) →
      Represents (b.map w) RB T V := by
  obtain ⟨X,Q,p,BA,GA,μ,νA,labels,pfn,gA,readA,origin,liftA,coh,test⟩ := rep
  obtain ⟨LA,lab⟩ := labels.1
  obtain ⟨i,si⟩ := sizeA
  obtain ⟨j,sj⟩ := sizeB
  obtain ⟨BB,GB,νB,gB,readB,liftB,transport⟩ := transport_grounded_branch_test C o g o' g'
    a b groundA groundB ZD e f align rows si sj small lab pfn gA readA origin liftA
  have zB : B.Models ZF := ZB
  obtainₛ T,hT := ⟪y ∈ RB | ¬ BadBranch(⌜b.map w⌝ₛ,⌜b.map X⌝ₛ,⌜b.map Q⌝ₛ,⌜b.map p⌝ₛ,GB,y)⟫
  have toB x (hx : A.mem x RA) : ∃ y, B.mem y RB ∧ f.map y = e.map x :=
    (f.full RB (e.map x)).mp (sameR ▸ e.mem.mpr hx)
  have toA y (hy : B.mem y RB) : ∃ x, A.mem x RA ∧ e.map x = f.map y :=
    (e.full RA (f.map y)).mp (sameR.symm ▸ f.mem.mpr hy)
  have compares {x y} (hx : A.mem x RA) (hy : B.mem y RB) (xy : e.map x = f.map y) :
      A.mem x S ↔ B.mem y T := by
    exact (test x hx).trans ((not_congr (transport x y xy (coh x hx))).trans
      ⟨fun nb => (hT y).mpr ⟨hy,nb⟩,fun h => ((hT y).mp h).2⟩)
  have eq : e.map S = f.map T := by
    apply ZD.1.eq_of_same_members _ _
    intro x
    constructor
    · intro hx
      obtain ⟨x₀,hs,rfl⟩ := (e.full S x).mp hx
      obtain ⟨y,hy,yx⟩ := toB x₀ (sub x₀ hs)
      exact (f.full T _).mpr ⟨y,(compares (sub x₀ hs) hy yx.symm).mp hs,yx⟩
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (f.full T x).mp hx
      have hyR := ((hT y).mp hy).1
      obtain ⟨x₀,hx₀,xy⟩ := toA y hyR
      exact (e.full S _).mpr ⟨x₀,(compares hx₀ hyR xy).mpr hy,xy⟩
  refine ⟨T,fun _ h => ((hT _).mp h).1,eq,?_⟩
  rintro V ⟨α,hα,k,ki⟩
  have labelB := Labels.image_full Z ZB b hw labels
  have mapFnB {S T F : M.Domain} (fn : Fn0_d (M:=M) S T F) :
      Fn0_d (M:=B) (b.map S) (b.map T) (b.map F) :=
    (fe_fn_image_l Z.1 ZB.1 b.map b.inj b.full _ _ _).mp fn
  have labA := (fe_fn_image_l Z.1 ZA.1 a.map a.inj a.full _ _ _).mp lab
  have traceA n := (liftA n).oldTrace a (origin n).1
  refine ⟨b.map X,b.map Q,b.map p,BB,GB,labelB,mapFnB pfn,gB,?_,?_,?_⟩
  · intro n v ev
    obtain ⟨n₀,hn,rfl⟩ := (b.full w n).mp (gB.bound_l ev).1
    let m : {n : M.Domain // M.mem n w} := ⟨n₀,hn⟩
    have ve := unique_edge gB ev (readB m)
    have h := liftB m
    exact ve.symm ▸ (show FilterZF.Maximal_d (ℳ:=B) (b.map X) (νB m) ∧ CompleteOn V (νB m)
      from ⟨h.1.1,completeOn_of_ed_complete ZB (b.mem.mpr hα) ki h.1.1 h.2⟩)
  · intro y hy n m v v' nv mv step
    obtain ⟨x,hx,xy⟩ := toA y hy
    obtain ⟨n₀,hn,rfl⟩ := (b.full w n).mp (gB.bound_l nv).1
    obtain ⟨m₀,hm,rfl⟩ := (b.full w m).mp (gB.bound_l mv).1
    let i₀ : {n : M.Domain // M.mem n w} := ⟨n₀,hn⟩
    let j₀ : {n : M.Domain // M.mem n w} := ⟨m₀,hm⟩
    have ve := unique_edge gB nv (readB i₀)
    have v'e := unique_edge gB mv (readB j₀)
    have stepA : Step (a.map Q) x (a.map n₀) (a.map m₀) := by
      apply (map_step e labA).mpr
      rw [align Q,xy,align n₀,align m₀]
      exact (map_step f (mapFnB lab)).mp step
    have proj0 := trace_projects Z a (traceA i₀) (traceA j₀) (liftA j₀).1 pfn (coh x hx i₀ j₀ stepA)
    rw [ve,v'e]
    exact projects_of_generated b (origin j₀).1 (liftB i₀).1 (liftB j₀).1 proj0
  · intro y hy
    exact (hT y).trans (and_iff_right hy)

include o g o' g' groundA groundB ZD align rows hw sameR sizeA sizeB in
/-- Every source UB set has an actual equal target UB set once these
cofinal source representations and recipient-side soundness are supplied.
The target set is identified across completeness degrees by injectivity. -/
theorem transfer_ub_of_cofinal_grounded (ofloor : M.IsOrdinal floor)
    (produce : CofinalGrounded a w floor RA) (sound : Sound (M:=B) (b.map w) RB)
    {S : A.Domain} (sub : A.MemberSubset S RA) (ub : UniversalBaire (a.map w) RA S) :
    ∃ T, B.MemberSubset T RB ∧ UniversalBaire (b.map w) RB T ∧ e.map S = f.map T := by
  obtain ⟨κ,hκ,_,rep⟩ := produce S sub ub floor ofloor
  obtain ⟨T,subT,eq,_⟩ := transfer_grounded_representation C o g o' g' a b groundA groundB ZD
    e f align rows hw sameR sizeA sizeB hκ sub rep
  refine ⟨T,subT,sound T subT (fun V => ?_),eq⟩
  obtain ⟨β,card,j,bij⟩ := ZFC.cardinal_rep_l IB (preserves_zfc_l o' C g') V
  obtain ⟨α,oα,rfl⟩ := every_ordinal_old Z o' g' b groundB card.1
  obtain ⟨κ',hκ',hα,rep'⟩ := produce S sub ub α oα
  obtain ⟨T',_,eq',spec⟩ := transfer_grounded_representation C o g o' g' a b groundA groundB ZD
    e f align rows hw sameR sizeA sizeB hκ' sub rep'
  have same : T' = T := f.inj (eq'.symm.trans eq)
  obtain ⟨k,inv⟩ := ZF.exists_inverseBijection ZB IB bij
  exact same ▸ spec V ⟨α,hα,k,inv.1⟩


include o g o' g' groundA groundB ZD align rows hw sameR sizeA sizeB in
/-- Pointwise UB comparison in both directions gives equality of the
actual two collections, without using their equality as an input. -/
theorem grounded_gamma_agreement (ofloor : M.IsOrdinal floor)
    (produceA : CofinalGrounded a w floor RA) (produceB : CofinalGrounded b w floor RB)
    (soundA : Sound (M:=A) (a.map w) RA) (soundB : Sound (M:=B) (b.map w) RB)
    {ΓA : A.Domain} {ΓB : B.Domain}
    (topA : TopGamma (M:=A) (a.map w) RA ΓA) (topB : TopGamma (M:=B) (b.map w) RB ΓB) :
    e.map ΓA = f.map ΓB := by
  apply ZD.1.eq_of_same_members _ _
  intro p
  constructor
  · intro hp
    obtain ⟨S,hS,rfl⟩ := (e.full ΓA p).mp hp
    obtain ⟨sub,ub⟩ := (topA S).mp hS
    obtain ⟨T,subT,ubT,eq⟩ := transfer_ub_of_cofinal_grounded C o g o' g'
      a b groundA groundB ZD e f align rows hw sameR sizeA sizeB ofloor produceA soundB sub ub
    exact (f.full ΓB _).mpr ⟨T,(topB T).mpr ⟨subT,ubT⟩,eq.symm⟩
  · intro hp
    obtain ⟨T,hT,rfl⟩ := (f.full ΓB p).mp hp
    obtain ⟨sub,ub⟩ := (topB T).mp hT
    obtain ⟨S,subS,ubS,eq⟩ := transfer_ub_of_cofinal_grounded C o' g' o g
      b a groundB groundA ZD f e (fun x => (align x).symm) (fun S q => (rows S q).symm)
      hw sameR.symm sizeB sizeA ofloor produceB soundA sub ub
    exact (e.full ΓA _).mpr ⟨S,(topA S).mpr ⟨subS,ubS⟩,eq.symm⟩

#print axioms transfer_grounded_representation
#print axioms transfer_ub_of_cofinal_grounded
#print axioms grounded_gamma_agreement
end Matched

end UltimateL.Sealing.Measure

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing.Measure
universe u

section RealSide
variable (c : Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "A" => extension_l c.M Z w.P w.U w.P w.J
local_alias "ZA" => preserves_zf_l (ct_order_l Z w.carrier w.order) Z w.generic

/-- The real side alone. The full common maps compare old checked objects
and the real spaces, not the UB collections. -/
structure RealCollapseSide (a : CountablePresentation c.C w.order w.generic) (R : A.Domain) where
  h : Collapse c
  outer : Structure.{u}
  model : outer.Models ZF
  e : FullMap A outer
  f : FullMap (Collapse.extension c h) outer
  l : FullMap c.M (Collapse.extension c h)
  checked : ∀ x, Gval_d c.M h.P h.U h.P h.H x (l.map x)
  commute : ∀ x, e.map (a.e.map x) = f.map (l.map x)
  RH : (Collapse.extension c h).Domain
  realH : Baire_d (kp_pair_l (ZF.modelsKP (Collapse.zf c h))) (l.map c.w) RH
  reals : e.map R = f.map RH

end RealSide

/-- External inputs are separated by what they supply: actual matching
reals, cofinal production of grounded systems, and UB soundness in each
extension. No field states agreement of the UB collections. -/
structure GroundedMatchInputs : Prop where
  realSide : ∀ (c : Context.{u}) (w : Window c)
    (a : CountablePresentation c.C w.order w.generic)
    (R : (extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic))) (a.e.map c.w) R →
      Nonempty (RealCollapseSide c w a R)
  tower : ∀ (c : Context.{u}) (w : Window c)
    (a : CountablePresentation c.C w.order w.generic)
    (R : (extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic))) (a.e.map c.w) R →
      ∀ floor, c.M.IsOrdinal floor → CofinalGrounded a.e c.w floor R ∧ Sound (a.e.map c.w) R
  collapse : ∀ (c : Context.{u}) (h : Collapse c)
    (l : FullMap c.M (Collapse.extension c h)),
    (∀ x, Gval_d c.M h.P h.U h.P h.H x (l.map x)) →
    ∀ R, Baire_d (kp_pair_l (ZF.modelsKP (Collapse.zf c h))) (l.map c.w) R →
      ∀ floor, c.M.IsOrdinal floor → CofinalGrounded l c.w floor R ∧ Sound (l.map c.w) R

private theorem common_size_floor {M : Structure.{u}} (C : M.Models ZFC) (A B : M.Domain) :
    ∃ floor, M.IsOrdinal floor ∧ M.CardinalLessOrEqual (pairs C) A floor ∧
      M.CardinalLessOrEqual (pairs C) B floor := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨α,cα,_,bijA⟩ := ZFC.cardinal_rep_l I C A
  obtain ⟨β,cβ,_,bijB⟩ := ZFC.cardinal_rep_l I C B
  obtain ⟨i,revA⟩ := ZF.exists_inverseBijection Z I bijA
  obtain ⟨j,revB⟩ := ZF.exists_inverseBijection Z I bijB
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) cα.1 cβ.1 with rfl | ab | ba
  · exact ⟨α,cα.1,⟨i,revA.1⟩,⟨j,revB.1⟩⟩
  · obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (cβ.1.transitive.memberSubset ab)
    exact ⟨β,cβ.1,ZF.exists_compositionInjection Z I revA.1 fi,⟨j,revB.1⟩⟩
  · obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (cα.1.transitive.memberSubset ba)
    exact ⟨α,cα.1,⟨i,revA.1⟩,ZF.exists_compositionInjection Z I revB.1 fi⟩

section ExactMatch
variable (c : Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "A" => extension_l c.M Z w.P w.U w.P w.J
local_alias "o" => ct_order_l Z w.carrier w.order
local_alias "ZA" => preserves_zf_l o Z w.generic

/-- Exactly the matching field of `TraceTests`, for the native arbitrary
countable-model route. This proves collection agreement from the two
representation inputs, not by identifying all sets of reals. -/
theorem GroundedMatchInputs.matching (H : GroundedMatchInputs.{u})
    (a : CountablePresentation c.C w.order w.generic) (R Γ : A.Domain)
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZA)) (a.i.map (a.j c.w)) R)
    (top : TopGamma (M:=A) (a.i.map (a.j c.w)) R Γ) : Nonempty (Match c w a.e R Γ) := by
  have wEq := (copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier a).1
  have real' := wEq ▸ real
  have top' := wEq ▸ top
  obtain ⟨m⟩ := H.realSide c w a R real'
  obtain ⟨floor,ofloor,sizeA,sizeB⟩ := common_size_floor c.C w.P m.h.P
  obtain ⟨produceA,soundA⟩ := H.tower c w a R real' floor ofloor
  obtain ⟨produceB,soundB⟩ := H.collapse c m.h m.l m.checked m.RH m.realH floor ofloor
  let ZB := Collapse.zf c m.h
  obtain ⟨Λ,topB⟩ := topGamma_exists ZB (m.l.map c.w) m.RH
  have rows := checked_sequences_of_real_agreement c w m.h a m.l m.checked m.model m.e m.f
    real m.realH m.reals m.commute
  have Γeq := grounded_gamma_agreement c.C o w.generic (Levy.poset Z m.h.levy) m.h.generic
    a.e m.l a.ground m.checked m.model m.e m.f m.commute rows c.omega m.reals sizeA sizeB ofloor
    produceA produceB soundA soundB top' topB
  exact ⟨⟨m.h,m.outer,m.model,m.e,m.f,m.l,m.checked,fun α _ => m.commute α,
    m.l.map c.w,m.RH,Λ,m.realH,topB,m.reals,Γeq⟩⟩

/-- In the well-founded comparison interface, the same proof supplies the
precise canonical-set predicate, by the repository's existing equivalence. -/
theorem GroundedMatchInputs.sameUB (H : GroundedMatchInputs.{u}) (wf : WellFounded c.M.mem) :
    ∃ h : Collapse c, SameUB c w wf h := by
  let a := actualTower c.C w.order w.generic c.omega c.woodin w.rank w.carrier
  obtain ⟨ω,hω,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtain ⟨R,r⟩ := baire_exists_l (pairs c.C) Z hω
  have eq := hω.eq_l Z.1 c.omega
  have real := countable_reals c.C w.order w.generic c.omega c.woodin w.rank w.carrier a (eq ▸ r)
  obtain ⟨Λ,top⟩ := topGamma_exists ZA (a.i.map (a.j c.w)) (a.i.map (a.j R))
  exact (match_iff c w wf a.e real top).mp (H.matching c w a _ _ real top)
end ExactMatch

#print axioms GroundedMatchInputs.matching
#print axioms GroundedMatchInputs.sameUB
end UltimateL.Sealing
