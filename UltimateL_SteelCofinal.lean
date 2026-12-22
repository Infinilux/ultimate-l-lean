import UltimateL_SteelWadge
import UltimateL_SteelFullForced

/-! A second sufficient condition for the reverse inclusion, using
only continuous reductions to images of individual ground UB sets. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Maximality
open Reduction
universe u

/-- This is an open cofinality condition. It does not follow just from
agreement on the reals or from the forward inclusion. -/
def GroundCofinal : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
    let D := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J
    ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
      UniversalBaire (M := D) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
        ∃ b, c.M.mem b Γ ∧ Reduces (M := D) (a.i.map (a.j c.w)) (a.i.map (a.j R))
          A (a.i.map (a.j b))

theorem steel_of_ground_cofinal (cof : GroundCofinal.{u}) : WFSteel.{u} := by
  refine ⟨?_,full_reverse_wf⟩
  intro c wf s a R Γ real good A sub ub
  obtain ⟨b,hb,red⟩ := cof c wf s a R Γ real good A sub ub
  have points (p : c.M.Domain) (hp : s.J p) : ∃ y, c.M.mem y p := by
    obtain ⟨_,_,_,_,stat⟩ := ((s.carrier p).mp (s.generic.proper p hp).1).1
    exact stat.2.2.1
  have hit := (ft_image_member_l (ZFC.models_zf_l c.C) s.order s.generic points
    (a.image b) (a.image Γ)).mpr hb
  exact countable_wadge c.C s.order s.generic c.omega c.woodin s.rank s.carrier a
    real good sub (a.i.mem.mpr hit) red

#print axioms steel_of_ground_cofinal
end UltimateL.Sealing
