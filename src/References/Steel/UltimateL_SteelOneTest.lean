import UltimateL_SteelBoth
import UltimateL_SteelFullProof

/-! A necessary and sufficient local test, rather than the stronger
sufficient condition that outer complementing trees occur in the range.
The presentation and the real space need be chosen only once per window. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

/-- Uniqueness is internal to the presentation data: neither the ground
nor the extension is required to be externally well-founded. -/
theorem countable_presentation_unique (c : Context.{u}) (s : Window c)
    (a b : CountablePresentation c.C s.order s.generic) : a = b := by
  let Z := ZFC.models_zf_l c.C
  let O := ct_order_l Z s.carrier s.order
  obtain ⟨p,hp⟩ := s.generic.inhabited
  obtain ⟨e,ck,_,_⟩ := check_map_l O Z s.generic hp
  have he : a.e.map = b.e.map := funext fun x =>
    ((gval_check_map_l O Z s.generic hp e ck x _).mp (a.ground x)).symm.trans
      ((gval_check_map_l O Z s.generic hp e ck x _).mp (b.ground x))
  have points (q : c.M.Domain) (hq : s.J q) : ∃ z, c.M.mem z q := by
    obtain ⟨_,_,_,_,stat⟩ := ((s.carrier q).mp (s.generic.proper q hq).1).1
    exact stat.2.2.1
  have hj : a.j = b.j := funext fun x =>
    (ft_image_eq_l Z s.order s.generic points (a.image x) (b.image x)).mpr rfl
  have hi : a.i.map = b.i.map := by
    funext q
    have copy := a.copy q
    rw [he] at copy
    exact Ct_copy_d.unique_l c.C s.order s.generic b.e.map (preserves_zf_l O Z s.generic)
      copy (b.copy q)
  rcases a with ⟨⟨ea,_,_⟩,_,ja,_,⟨ia,_,_⟩,_⟩
  rcases b with ⟨⟨eb,_,_⟩,_,jb,_,⟨ib,_,_⟩,_⟩
  change ea = eb at he
  change ja = jb at hj
  change ia = ib at hi
  subst eb jb ib
  rfl

/-- For each window, choose just one presentation and one real space.
No ground Γ is supplied. Coverage is tested internally in the quotient,
not in the outer model as required by `CountableTowerTreeSelection`. -/
def OneLocalTest : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ s : Window c,
    ∃ (a : CountablePresentation c.C s.order s.generic) (R : c.M.Domain),
      Baire_d (pairs c.C) c.w R ∧
      let Z := ZFC.models_zf_l c.C
      let D := extension_l c.M Z s.P s.U s.P s.J
      let CN := ft_models_zfc_l c.C c.omega s.rank
        (Ct_carrier_d.refines_l (pairs c.C) s.carrier) s.order s.generic
      ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
        UniversalBaire (M := D) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
        LocalTrees (ZFC.models_zf_l CN) a.i (a.j c.w) A

/-- The full tower contributes no extra obligation. The backward direction
uses uniqueness to transfer the one chosen test to every presentation. -/
theorem wfSteel_iff_one_local_test : WFSteel.{u} ↔ OneLocalTest.{u} := by
  constructor
  · intro steel c wf s
    let Z := ZFC.models_zf_l c.C
    obtain ⟨a⟩ := countable_presentation c.C s.order s.generic c.omega c.woodin s.rank s.carrier
    obtain ⟨R,real⟩ := baire_exists_l (pairs c.C) Z c.omega
    obtain ⟨Γ,good⟩ := topGamma_exists Z c.w R
    exact ⟨a,R,real,(countable_steel_iff_trees c.C s.order s.generic c.omega s.rank
      s.carrier a real good).mp (steel.countable c wf s a R Γ real good)⟩
  · intro test
    constructor
    · intro c wf s a R Γ real good
      obtain ⟨b,S,other,trees⟩ := test c wf s
      obtain rfl := countable_presentation_unique c s a b
      obtain rfl := baire_unique_l (pairs c.C) (ZFC.models_zf_l c.C).1 real other
      exact (countable_steel_iff_trees c.C s.order s.generic c.omega s.rank
        s.carrier a real good).mpr trees
    · intro c _ V P U J order g rank car a R Γ _ good
      exact full_steel c.C order g c.omega rank car a c.sc good

end UltimateL.Sealing
