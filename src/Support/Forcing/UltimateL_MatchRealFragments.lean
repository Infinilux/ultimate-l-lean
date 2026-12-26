import UltimateL_SharedCuts
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedCollapse
import YesMetaZFC.SetTheory.Stationary.SingleTowerHeight
import YesMetaZFC.SetTheory.InaccessibleHierarchy

/-! # Bounded generic fragments follow from real agreement

A full common embedding identifies real codes, not just their extensions
at standard digits. A subset of an internally countable transitive set has
a rooted real code; pulling that code back recovers the actual subset even
in an externally ill-founded ZFC model. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Maximality UltimateL.Intro

universe u v
section Coding
variable {A B : Structure.{u}} {D : Structure.{v}}
    (ZA : A.Models ZF) (ZB : B.Models ZF) (ZD : D.Models ZF)
    (e : FullMap A D) (f : FullMap B D)
    {wA RA : A.Domain} {wB RB : B.Domain}
    (realA : Baire_d (kp_pair_l (ZF.modelsKP ZA)) wA RA)
    (realB : Baire_d (kp_pair_l (ZF.modelsKP ZB)) wB RB)
    (same : e.map RA = f.map RB)
local_alias "IA" => kp_pair_l (ZF.modelsKP ZA)
local_alias "IB" => kp_pair_l (ZF.modelsKP ZB)

include realA in
private theorem rooted_code_in_countable_cover {X : A.Domain} (tr : A.TransitiveSet X)
    (count : A.CardinalLessOrEqual IA X wA) {x : A.Domain}
    (sub : A.MemberSubset x X) : ∃ r, Rc_read_d IA wA r x := by
  obtainₛ Y, add := ⟪X ∪ {x}⟫
  have tY : A.TransitiveSet Y := fun a ha b hb => (add b).mpr <| .inl <|
    ((add a).mp ha).elim (fun h => tr a h b hb) (fun eq => sub b (eq ▸ hb))
  exact rc_read_exists_l ZA realA.1 tY ((add x).mpr (.inr rfl))
    (ZF.countable_insert_l IA ZA realA.1 count add)

private theorem countable_root_of_code {N : Structure.{u}} (Z : N.Models ZF)
    {w r x : N.Domain} (h : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) w r x) :
    N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) x w := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨_,o,D,R,T,J,_,_,read,iso,ox⟩ := h
  have xT := (iso.function.bound_l ox).2
  obtain ⟨U,rel,_,diag,_,_⟩ := read
  have dw : N.MemberSubset D w := fun i hi => (rel.2 i i ((diag i).mp hi)).1
  obtain ⟨g,inv⟩ := ZF.exists_inverseBijection Z I (iso.bijection_l (ZF.modelsKP Z))
  obtain ⟨j,inc⟩ := ZF.exists_inclusionInjection Z I (iso.transitive x xT)
  obtain ⟨j',inc'⟩ := ZF.exists_inclusionInjection Z I dw
  have hT : N.CardinalLessOrEqual I T w := ZF.exists_compositionInjection Z I inv.1 inc'
  obtain ⟨k,kk⟩ := hT
  exact ZF.exists_compositionInjection Z I inc kk

include ZD realA realB same in
/-- Real equality in a full common model transfers every subset of a
source-countable transitive set, and certifies that the recovered subset is
internally countable in the other model. No external collapse is used. -/
theorem transfer_countable_subset_by_reals {X : A.Domain} (tr : A.TransitiveSet X)
    (count : A.CardinalLessOrEqual IA X wA) {x : A.Domain} (sub : A.MemberSubset x X) :
    ∃ y, e.map x = f.map y ∧ B.CardinalLessOrEqual IB y wB := by
  obtain ⟨r,code⟩ := rooted_code_in_countable_cover ZA realA tr count sub
  have mem := (realA.2 r).mpr (fn0_function_l (ZF.modelsKP ZA) (rc_read_binary_l ZA code))
  obtain ⟨s,_,eq⟩ := (f.full RB (e.map r)).mp <| same ▸ e.mem.mpr mem
  have wAE := image_omega_kp_l e.map e.inj e.full ZA (ZF.modelsKP ZD) realA.1
  have wBE := image_omega_kp_l f.map f.inj f.full ZB (ZF.modelsKP ZD) realB.1
  have wEq := wAE.eq_l ZD.1 wBE
  have outer := code.image_l ZA ZD e.map e.inj e.full (realA.1.isOrdinal (ZF.modelsKP ZA))
  rw [wEq,←eq] at outer
  obtain ⟨y,ycode,yeq⟩ := rc_read_pull_l ZB ZD f.map f.inj f.full realB.1 outer
  exact ⟨y,yeq.symm,countable_root_of_code ZB ycode⟩

end Coding

section Tower
variable (c : Context.{u}) (w : Window c) (h : Collapse c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "A" => extension_l c.M Z w.P w.U w.P w.J
local_alias "B" => Collapse.extension c h
local_alias "ZA" => preserves_zf_l (ct_order_l Z w.carrier w.order) Z w.generic
local_alias "ZB" => Collapse.zf c h
variable (a : CountablePresentation c.C w.order w.generic)
    (k : FullMap c.M B)
    (ground : ∀ x, Gval_d c.M h.P h.U h.P h.H x (k.map x))
    {D : Structure.{v}} (ZD : D.Models ZF) (e : FullMap A D) (f : FullMap B D)
    {r : A.Domain} {u s : B.Domain}
    (realA : Baire_d (kp_pair_l (ZF.modelsKP ZA)) (a.i.map (a.j c.w)) r)
    (realB : Baire_d (kp_pair_l (ZF.modelsKP ZB)) u s)
    (same : e.map r = f.map s)
    (align : ∀ W, e.map (a.e.map W) = f.map (k.map W))

/-- Every checked V_beta below the tower height is internally countable.
The Hartogs comparison is internal even when the external model is ill-founded. -/
theorem tower_bounded_rank_countable {β W : c.M.Domain} (low : c.M.mem β c.δ)
    (rank : V_d I β W) : A.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZA))
      (a.e.map W) (a.i.map (a.j c.w)) := by
  have wd := c.woodin
  have hw := c.omega
  obtain ⟨S,bS⟩ := baire_exists_l I Z hw
  have iw := (countable_reals c.C w.order w.generic hw wd w.rank w.carrier a bS).1
  have ew := image_omega_kp_l a.e.map a.e.inj a.e.full Z (ZF.modelsKP ZA) hw
  have ωeq := iw.eq_l ZA.1 ew
  obtain ⟨height,_⟩ := ct_height_l c.C hw wd w.rank w.carrier w.order w.generic
    a.e.map a.e.inj a.e.full a.ground a.i.map a.i.inj a.i.full a.copy (a.image c.w) ωeq
  obtain ⟨w',_,ow,above,reg,strong,_,_⟩ := wd
  obtain ⟨μ,hμ,j,ij⟩ := ZFC.inaccessible_level_small_l I c.C hw (ow.eq_l Z.1 hw ▸ above) reg strong low rank
  have jA := image_injection_l (hEN := ZA.1) (hPN := KP.exists_pair (ZF.modelsKP ZA))
    a.e.map a.e.inj a.e.full ij
  have hμA := a.e.mem.mpr hμ
  obtain ⟨g,ig⟩ := (height.2 (a.e.map μ) (height.1.mem hμA)).mp hμA
  rw [ωeq]
  exact ZF.exists_compositionInjection ZA (kp_pair_l (ZF.modelsKP ZA)) jA ig


include ZD ground realA realB same align in
/-- Real agreement and agreement on the old ground yield both bounded
generic traces. This is stronger than merely transferring reals:
it is the hypothesis of the pre-existing checked-sequence transfer. -/
theorem shared_cuts_at_of_real_agreement : Keeps c.C c.δ w.J k ∧ Keeps c.C c.δ h.H a.e := by
  have zA : A.Models ZF := ZA
  have zB : B.Models ZF := ZB
  constructor
  · intro β W low rank
    have tr := image_transitive_l a.e.map a.e.full (v_transitive_l I rank)
    have count := tower_bounded_rank_countable c w a low rank
    obtain ⟨J,hJ,_⟩ := w.generic.value_set_l Z (ct_order_l Z w.carrier w.order) a.e.map a.ground
    let W' := a.e.map W
    obtainₛ x, read := ⟪t ∈ W' | t ∈ J⟫
    have sub : A.MemberSubset x W' := fun y hy => ((read y).mp hy).1
    obtain ⟨y,eq,_⟩ := transfer_countable_subset_by_reals ZA ZB ZD e f realA realB same tr count sub
    refine ⟨y,fun p hp => ?_⟩
    rw [←f.mem,←align p,←eq,e.mem,read]
    exact ⟨fun hx => by
      obtain ⟨q,hq,hqp⟩ := (hJ _).mp hx.2
      exact (a.e.inj hqp) ▸ hq,
      fun gp => ⟨a.e.mem.mpr hp,(hJ _).mpr ⟨p,gp,rfl⟩⟩⟩
  · intro β W low rank
    have trA := image_transitive_l a.e.map a.e.full (v_transitive_l I rank)
    have trB := image_transitive_l k.map k.full (v_transitive_l I rank)
    have countA := tower_bounded_rank_countable c w a low rank
    obtain ⟨v,hv,count⟩ := transfer_countable_subset_by_reals ZA ZB ZD e f realA realB same trA countA
      (fun x (hx : A.mem x (a.e.map W)) => hx)
    have ev : v = k.map W := f.inj (hv.symm.trans (align W))
    have countB : B.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZB)) (k.map W) u := ev ▸ count
    obtain ⟨H,hH,_⟩ := h.generic.value_set_l Z (Levy.poset Z h.levy) k.map ground
    let W' := k.map W
    obtainₛ x, read := ⟪t ∈ W' | t ∈ H⟫
    have sub : B.MemberSubset x W' := fun y hy => ((read y).mp hy).1
    obtain ⟨y,eq,_⟩ := transfer_countable_subset_by_reals ZB ZA ZD f e realB realA same.symm trB countB sub
    refine ⟨y,fun p hp => ?_⟩
    rw [←e.mem,align p,←eq,f.mem,read]
    exact ⟨fun hx => by
      obtain ⟨q,hq,hqp⟩ := (hH _).mp hx.2
      exact (k.inj hqp) ▸ hq,
      fun gp => ⟨k.mem.mpr hp,(hH _).mpr ⟨p,gp,rfl⟩⟩⟩
include ZD ground realA realB same align in
theorem sharedCuts_of_real_agreement : SharedCuts c w h := by
  obtain ⟨left,right⟩ := shared_cuts_at_of_real_agreement c w h a k ground ZD e f realA realB same align
  exact ⟨a.e,k,left,right⟩

end Tower


section CommonSequence
variable {M B : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {w δ P U X : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l ord Z g
variable (a : FullMap M E) (ground : ∀ x, Gval_d M P U P G x (a.map x))
    (bounded : BoundedHits C w δ P U G) (ZB : B.Models ZF) (b : FullMap M B)
    (keep : Keeps C δ G b) {O : Structure.{v}} (ZO : O.Models ZF)
    (e : FullMap E O) (f : FullMap B O)
    (align : ∀ x, e.map (a.map x) = f.map (b.map x))

include ord g ground bounded ZB keep ZO align in
/-- Read the entire sequence graph inside the other model using only its
bounded generic fragment. Equality is in the specified common model,
rather than a collapse requiring external well-foundedness. -/
theorem BoundedHits.transfer_common {s : E.Domain} (fn : Fn0_d (M:=E) (a.map w) (a.map X) s) :
    ∃ t, Fn0_d (M:=B) (b.map w) (b.map X) t ∧ e.map s = f.map t := by
  obtain ⟨β,W,Y,T,low,rank,read⟩ := bounded.read C ord g a ground fn
  obtain ⟨H,hH⟩ := keep β W low rank
  let Y' := b.map Y
  let T' := b.map T
  let W' := b.map W
  obtainₛ t,law := ⟪z ∈ Y' | ∃ p ∈ W', p ∈ H ∧ entry_sat_l(p,z,T')⟫
  have entry := image_entry_iff_l b.map b.inj b.full (KP.exists_pair (ZF.modelsKP Z)) ZB.1
  have eq : e.map s = f.map t := by
    apply ZO.1.eq_of_same_members _ _
    intro z
    constructor
    · intro hz
      obtain ⟨v,hv,rfl⟩ := (e.full _ _).mp hz
      obtain ⟨p,u,gp,pW,uY,pu,rfl⟩ := (read v).mp hv
      exact (f.full _ _).mpr ⟨b.map u,(law _).mpr ⟨b.mem.mpr uY,b.map p,b.mem.mpr pW,
        (hH p pW).mpr gp,(entry p u T).mp pu⟩,(align u).symm⟩
    · intro hz
      obtain ⟨v,hv,rfl⟩ := (f.full _ _).mp hz
      obtain ⟨vY,q,qW,qH,qu⟩ := (law v).mp hv
      obtain ⟨u,uY,rfl⟩ := (b.full _ _).mp vY
      obtain ⟨p,pW,rfl⟩ := (b.full _ _).mp qW
      exact (e.full _ _).mpr ⟨a.map u,(read _).mpr ⟨p,u,(hH p pW).mp qH,pW,uY,
        (entry p u T).mpr qu,rfl⟩,align u⟩
  have src := (fe_fn_image_l ZE.1 ZO.1 e.map e.inj e.full _ _ _).mp fn
  refine ⟨t,(fe_fn_image_l ZB.1 ZO.1 f.map f.inj f.full _ _ _).mpr ?_,eq⟩
  rw [←align w,←align X,←eq]
  exact src
end CommonSequence


section CheckedSequences
variable (c : Context.{u}) (w : Window c) (h : Collapse c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "A" => extension_l c.M Z w.P w.U w.P w.J
local_alias "B" => Collapse.extension c h
local_alias "OA" => ct_order_l Z w.carrier w.order
local_alias "OB" => Levy.poset Z h.levy
local_alias "ZA" => preserves_zf_l OA Z w.generic
local_alias "ZB" => Collapse.zf c h
variable (a : CountablePresentation c.C w.order w.generic)
    (k : FullMap c.M B)
    (ground : ∀ x, Gval_d c.M h.P h.U h.P h.H x (k.map x))
    {D : Structure.{v}} (ZD : D.Models ZF) (e : FullMap A D) (f : FullMap B D)
    {r : A.Domain} {u s : B.Domain}
    (realA : Baire_d (kp_pair_l (ZF.modelsKP ZA)) (a.i.map (a.j c.w)) r)
    (realB : Baire_d (kp_pair_l (ZF.modelsKP ZB)) u s)
    (same : e.map r = f.map s)
    (align : ∀ X, e.map (a.e.map X) = f.map (k.map X))

include ZD ground realA realB same align in
/-- Equal real spaces identify the actual checked-value sequence graphs
in both directions. The checked value set X is arbitrary and need not
itself have rank below δ. -/
theorem checked_sequences_of_real_agreement (X : c.M.Domain) (x : D.Domain) :
    (∃ q, Fn0_d (a.e.map c.w) (a.e.map X) q ∧ e.map q = x) ↔
    (∃ q, Fn0_d (k.map c.w) (k.map X) q ∧ f.map q = x) := by
  rcases shared_cuts_at_of_real_agreement c w h a k ground ZD e f realA realB same align with ⟨left,right⟩
  have bdA := tower_bounded_hits c.C c.omega c.woodin w.rank w.carrier w.order w.generic
  have bdB := Levy.bounded_hits c.C c.omega h.levy c.woodin w.rank h.generic
  constructor
  · rintro ⟨q,fn,rfl⟩
    obtain ⟨t,ft,eq⟩ := bdA.transfer_common c.C OA w.generic a.e a.ground ZB k left ZD e f align fn
    exact ⟨t,ft,eq.symm⟩
  · rintro ⟨q,fn,rfl⟩
    obtain ⟨t,ft,eq⟩ := bdB.transfer_common c.C OB h.generic k ground ZA a.e right ZD f e
      (fun x => (align x).symm) fn
    exact ⟨t,ft,eq.symm⟩
end CheckedSequences

#print axioms checked_sequences_of_real_agreement
#print axioms transfer_countable_subset_by_reals
#print axioms sharedCuts_of_real_agreement
#print axioms BoundedHits.transfer_common
end UltimateL.Sealing
