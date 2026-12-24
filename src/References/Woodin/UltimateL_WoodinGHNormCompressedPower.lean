import UltimateL_WoodinGHNormEarlierFunction
import UltimateL_WoodinGHNormNoNewRealSets

/-! Recover the image of the true power set parameter without requiring
it in advance among the finite parameters of a previously built hull.
It is exactly the real part of the entire transitive collapse and of
its genuine Jensen predecessor, not asserted of its full successor. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1500000

noncomputable def ghNormPowerPick : UnarySchema 2 :=
  ⟨closedₛ .conj (.mem .newest (.bound 1)) (Formula.isPowerSet .newest (.bound 2))⟩
noncomputable def ghNormPowerQueries : Lr_family := ⟨2,ghNormPowerPick⟩::ghNormTapeQueries

variable {w R S U A H G C F α V i X γ V' U' X' W : M.Domain} {extra : List M.Domain} {Φ : Lr_family}
include Z in
theorem gh_norm_compressed_power (m : GhNormProperMicro Z w R S α V U i X extra Φ A H G C F γ V' U' X')
    (qs : ∀q∈ghNormPowerQueries,q∈Φ) (ss : M.TransitiveSet S) (rs : M.mem R S) (tu : M.TransitiveSet U)
    (wx : M.mem W X) (px : ∀Y,M.mem Y W ↔ M.mem Y U ∧ M.MemberSubset Y R) (wv : M.MemberSubset W V) :
    ∃ W', Rd_entry_d W W' F ∧ M.mem W' X' ∧ M.MemberSubset W' V' ∧
      (∀Y,M.mem Y W' ↔ M.mem Y C ∧ M.MemberSubset Y R) ∧
      ∀Y,M.mem Y W' ↔ M.mem Y V' ∧ M.MemberSubset Y R := by
  let fr := m.fragment
  let co := m.collapse
  let hn : Nonempty {z // M.mem z H} := ⟨⟨S,fr.center⟩⟩
  let an : Nonempty {z // M.mem z A} := ⟨⟨S,fr.inclusion S fr.center⟩⟩
  let N := rt_model_l A an
  have hx := (co.copy.function.bound_l m.micro_image).1
  have rh := fr.seed R rs
  have xa := fr.inclusion X hx
  have wa := m.transitive X xa W wx
  let ρ : Env (rt_model_l H hn) 2 := ⟨fun j=>[⟨X,hx⟩,⟨R,rh⟩].get j,fun _=>⟨S,fr.center⟩⟩
  let η := image_env_l (ghHullInc fr.inclusion hn an) ρ
  have pow (a : N.Domain) : N.MemberSubset a ⟨R,fr.inclusion R rh⟩ ↔ M.MemberSubset a.val R :=
    ⟨fun sub z za=>sub ⟨z,m.transitive a.val a.property z za⟩ za,
     fun sub z za=>sub z.val za⟩
  have truth (y : N.Domain) : ghNormPowerPick.denote η y ↔
      M.mem y.val X ∧ ∀z : N.Domain,M.mem z.val y.val ↔ M.MemberSubset z.val R := by
    simp only [ghNormPowerPick,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_isPowerSet_iff]
    change (_ ∧ (∀ z : N.Domain, _ ↔ N.MemberSubset z ⟨R,fr.inclusion R rh⟩)) ↔ _
    exact and_congr_right fun _=>forall_congr' fun z=>⟨fun h=>h.trans (pow z),fun h=>h.trans (pow z).symm⟩
  have yes := (truth ⟨W,wa⟩).mpr ⟨wx,fun z=>(px z.val).trans (and_iff_right (tu A m.carrier z.val z.property))⟩
  obtain ⟨y,hy⟩ := fr.queries ⟨2,ghNormPowerPick⟩ (qs _ List.mem_cons_self) ρ ⟨⟨W,wa⟩,yes⟩
  have zpow := (truth (ghHullInc fr.inclusion hn an y)).mp hy
  have eq : y.val=W := by
    apply Z.1.eq_of_same_members
    intro z
    by_cases za : M.mem z A
    · exact (zpow.2 ⟨z,za⟩).trans ((px z).trans (and_iff_right (tu A m.carrier z za))).symm
    · exact iff_of_false (fun zy=>za (m.transitive y.val (fr.inclusion _ y.property) z zy))
        (fun zw=>za (m.transitive W wa z zw))
  have wh : M.mem W H := eq ▸ y.property
  obtain ⟨W',_,ww⟩ := co.copy.function.2.1 W wh
  have w'v := (fr.transfer Z m.transitive co ghNormSubsetBlock gh_norm_subset_block_closed (.atom ..)
    (fun q h=>qs q (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h))))
    (fun j : Fin 2=>[W,V].get j) (fun j : Fin 2=>[W',V'].get j)
    (Fin.cases ww (Fin.cases m.level_image (fun j=>j.elim0)))).mp
    ((Formula.satisfies_subset_iff _ _ _).mpr (show M.MemberSubset W V from wv))
  have w'v' : M.MemberSubset W' V' := (Formula.satisfies_subset_iff _ _ _).mp w'v
  have w'c := (co.copy.function.bound_l ww).2
  have exactC z : M.mem z W' ↔ M.mem z C ∧ M.MemberSubset z R := by
    constructor
    · intro zw
      have zc := co.transit W' w'c z zw
      obtain ⟨a,az⟩ := co.copy.onto z zc
      have aw := (co.copy.member a W z W' az ww).mpr zw
      have ar := ((px a).mp aw).2
      have same := co.subsets a (co.copy.function.bound_l az).1 (fun v va=>ss R rs v (ar v va))
      have eqv := (fn0_function_l K co.copy.function).1.2 a a z same az
      exact ⟨zc,eqv ▸ ar⟩
    · rintro ⟨zc,zr⟩
      obtain ⟨a,az⟩ := co.copy.onto z zc
      have ar := GhNormFragmentCopy.subset_up Z fr m.transitive co (fun q h=>qs q (List.mem_cons_of_mem _ h)) rs az zr
      have au := tu A m.carrier a (fr.inclusion a (co.copy.function.bound_l az).1)
      exact (co.copy.member a W z W' az ww).mp ((px a).mpr ⟨au,ar⟩)
  refine ⟨W',ww,(co.copy.member W X W' X' ww m.micro_image).mp wx,w'v',exactC,?_⟩
  intro z
  exact ⟨fun h=>⟨w'v' z h,((exactC z).mp h).2⟩,fun h=>(exactC z).mpr
    ⟨co.transit V' (co.copy.function.bound_l m.level_image).2 z h.1,h.2⟩⟩

#print axioms gh_norm_compressed_power
end UltimateL.Intro.RankMarker
