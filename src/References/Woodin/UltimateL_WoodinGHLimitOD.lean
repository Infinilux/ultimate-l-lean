import UltimateL_WoodinGHDegree
import UltimateL_WoodinGHSelectedLimit

/-! The upward step for the selected carriers. Only two ordinals are
parameters: the ordinal height and a tag for the signed continuous degree.
The seed is existentially quantified, with its native tests in the carrier. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Intro.RankMarker
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhLimitHeader_d / ghLimitHeader_m (S Y α β) in M using Z, Z.1, I :=
  ⟪S ∈ Y ∧ (∀ a ∈ Y, a ⊆ Y) ∧ (∀ a, a ∈ β ↔ a ∈ Y ∧ Formula.satisfies_isOrdinal_iff(a)) ∧
    ∃ w R F A, baire_sat_l(w,R) ∧ fseq_space_sat_l(w,w,F) ∧ A ⊆ R ∧
      GhDegree_d(R,F,A,α) ∧ ∃ p, pair_sat_l(p,A,R) ∧ tc_sat_l(p,S)⟫

noncomputable def ghLimitFormula : Formula 1 3 :=
  .existsE (.conj (ghLimitHeader_m .newest (.bound 1) (.bound 2) (.bound 3))
    (lr_rel_m (ghReady_m .newest) (.bound 1) (fun _ : Fin 1 => .newest)))

theorem ghLimitFormula_closed : ghLimitFormula.FreeClosed :=
  ⟨ghLimitHeader_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    lr_rel_closed_l _ (ghReady_m_freeClosed _ rfl) _ _ rfl (fun _ => rfl)⟩

noncomputable def ghLimitSchema : UnarySchema 2 :=
  ⟨closedₛ[ghLimitFormula_closed] ghLimitFormula⟩

include Z

theorem gh_limit_read (α β Y : M.Domain) :
    ghLimitSchema.denote (⟨fun i => [α,β].get i,fun _ => α⟩ : Env M 2) Y ↔
      ∃ S, GhLimitHeader_d Z S Y α β ∧ ∃ sY : M.mem S Y, GhReadyAt (M := M) S Y sY := by
  let ρ : Env M 2 := ⟨fun i => [α,β].get i,fun _ => α⟩
  have test (S) (h : GhLimitHeader_d Z S Y α β) :
      Formula.satisfies ((ρ.push Y).push S)
        (lr_rel_m (ghReady_m .newest) (.bound 1) (fun _ : Fin 1 => .newest)) ↔
          GhReadyAt (M := M) S Y h.1 := by
    let N := rt_model_l Y ⟨⟨S,h.1⟩⟩
    let η : Env N 1 := ⟨fun _ => ⟨S,h.1⟩,fun _ => ⟨S,h.1⟩⟩
    exact (sc_relative_sat_l h.2.1 _ (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)
      η ((ρ.push Y).push S) (.bound 1) (fun _ : Fin 1 => .newest) rfl (fun _ => rfl)).trans
      (ghReady_sat_l (rt_model_ext_l Z.1 h.2.1 _) η .newest)
  simp only [schema_read,ghLimitSchema,ghLimitFormula,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,ghLimitHeader_sat_l Z]
  exact ⟨fun ⟨S,h,r⟩ => ⟨S,h,h.1,(test S h).mp r⟩,
    fun ⟨S,h,_,r⟩ => ⟨S,h,(test S h).mpr r⟩⟩

set_option maxHeartbeats 1000000 in
/-- Within one model, a candidate needs only the ordinal tag of its
degree, not an ordinal definition of the real-set parameter itself. -/
theorem gh_od_of_degree {w R F A S Y α : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w F)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (tr : M.TransitiveSet Y) (sY : M.mem S Y) (ready : GhReadyAt (M := M) S Y sY)
    (ord : M.IsOrdinal α) (tag : GhDegree_d Z R F A α) : Od_d (M := M) Y := by
  obtain ⟨β,lim,lev,ht,cross⟩ := gh_ready_limit Z tr sY ready
  let ρ : Env M 2 := ⟨fun i => [α,β].get i,fun _ => α⟩
  refine od_of_unique_l Z ghLimitSchema ρ
    (Fin.cases ord (Fin.cases lim.1 (fun i => i.elim0))) ?_
  intro U
  refine (gh_limit_read Z α β U).trans ⟨?_,?_⟩
  · rintro ⟨T,⟨_,trU,htU,v,r,f,B,hr,hf,_,tagB,t⟩,tU,good⟩
    obtain rfl : v = w := hr.1.eq_l Z.1 real.1
    obtain rfl : r = R := baire_unique_l I Z.1 hr real
    obtain rfl : f = F := Z.1.eq_of_same_members _ _ fun a => (hf a).trans (finite a).symm
    obtain ⟨γ,_,levU,ordU,closeU⟩ := gh_ready_limit Z trU tU good
    obtain rfl : γ = β := Z.1.eq_of_same_members _ _ fun a => (ordU a).trans (htU a).symm
    exact gh_limit_eq_of_native_mutual Z real finite lim (A := B) (B := A) t seed
      levU lev tU sY closeU cross good.2.2 ready.2.2
      (gh_degree_compare Z tag tagB) (gh_degree_compare Z tagB tag)
  · rintro rfl
    exact ⟨S,⟨sY,tr,ht,w,R,F,A,real,finite,sub,tag,seed⟩,sY,ready⟩

theorem gh_od_of_ready_limit {w R F A S Y x : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w F)
    (minimum : GhDegreeMinimum Z R F) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (tr : M.TransitiveSet Y)
    (sY : M.mem S Y) (ready : GhReadyAt (M := M) S Y sY)
    (law : DefinedOn (M := M) Y x) : Od_d (M := M) x := by
  obtain ⟨_,ord,tag⟩ := gh_degree_exists Z minimum sub
  exact od_of_level Z (gh_od_of_degree Z real finite sub seed tr sY ready ord tag) law

#print axioms gh_od_of_degree
#print axioms gh_od_of_ready_limit
end UltimateL.Intro.Remark44.Bounded
