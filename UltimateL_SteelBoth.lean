import UltimateL_SteelRange
import UltimateL_SteelFull
import UltimateL_WellFoundedSealing
import UltimateL_TowerCopy

/-! A common sufficient condition for the two well-founded cases in
HANDOFF.md. The unbounded map for the full tower comes from TowerCopy.
The tree selection statement below is an outstanding hypothesis. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Intro UltimateL.CoveringInternal
open UltimateL.Seed
universe u

theorem tower_ordinals {M : Structure.{u}} (C : M.Models ZFC)
    (wf : WellFounded M.mem) {w δ V P U : M.Domain} {J : M.Domain → Prop} {k : Kind}
    (t : Tower (pairs C) k w δ V P U) (g : Generic_d M P U P J)
    (i : FullMap (ft_structure_l (ZFC.models_zf_l C) t.graph g)
      (extension_l M (ZFC.models_zf_l C) P U P J)) :
    ∀ H, (extension_l M (ZFC.models_zf_l C) P U P J).IsOrdinal H →
      ∃ h, i.map h = H := by
  let Z := ZFC.models_zf_l C
  intro H oh
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨e,ck,_,_,old⟩ := check_map_ordinals_l t.order Z g hb
  obtain ⟨x,ox,rfl⟩ := (old H).mp oh
  obtain ⟨p,im⟩ := ft_image_total_l Z t.graph g x
  obtain ⟨l,hl⟩ := (ordinal_comparison C t g wf i ox im).1
  exact ⟨l,((gval_check_map_l t.order Z g hb e ck x (i.map l)).mp hl).symm⟩

/-- The countable-tower-only form of the outstanding range-selection
obligation. This avoids assuming the same selection principle for full
towers, whose reverse inclusion is proved independently in
UltimateL_SteelFullProof.lean. -/
def CountableTowerTreeSelection : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem →
    ∀ (s : Window c)
      (a : CountablePresentation c.C s.order s.generic) (R : c.M.Domain),
      Baire_d (pairs c.C) c.w R →
      ∀ A,
        (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).MemberSubset
          A (a.i.map (a.j R)) →
        UniversalBaire
          (M := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J)
          (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
        RangePairs
          (preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order)
            c.C s.generic)
          a.i (a.j c.w) A

/-- Reduce the well-founded countable Steel inclusion to exactly the
range-selection instances that are used by its proof. -/
theorem countable_steel_of_selection (sel : CountableTowerTreeSelection.{u})
    (c : Context.{u}) (wf : WellFounded c.M.mem) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain)
    (real : Baire_d (pairs c.C) c.w R) (good : TopGamma (M := c.M) c.w R Γ) :
    SteelInclusion c.C s.order s.generic a (w := c.w) R Γ := by
  let Z := ZFC.models_zf_l c.C
  obtain ⟨p,hp⟩ := s.generic.inhabited
  let t : Tower (pairs c.C) .countable c.w c.δ s.V s.P s.U :=
    ⟨c.omega,(inaccessible c.C c.sc).2.2,s.rank,s.carrier,s.order,
      ct_order_l Z s.carrier s.order,⟨p,hp⟩⟩
  exact countable_steel_of_range c.C s.order s.generic c.omega s.rank s.carrier a wf
    c.count (tower_ordinals c.C wf t s.generic a.i) real good
    (fun A sub ub => sel c wf s a R real A sub ub)

/-- The countable-tower range-selection input is sufficient for the
well-founded Steel inclusion: the countable case uses it, while the
full-tower case is discharged by the independent supercompact proof. -/
theorem steel_of_selection (sel : CountableTowerTreeSelection.{u}) : WFSteel.{u} := by
  constructor
  · intro c wf s a R Γ real good
    exact countable_steel_of_selection sel c wf s a R Γ real good
  · intro c V P U J order g rank car a R Γ real good
    exact full_steel c.C order g c.omega rank car a c.sc good

#print axioms tower_ordinals
#print axioms steel_of_selection
end UltimateL.Sealing
