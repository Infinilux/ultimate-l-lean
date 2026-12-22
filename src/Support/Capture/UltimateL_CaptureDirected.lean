import UltimateL_CaptureZFC
import UltimateL_PrelimDirected
import YesMetaZFC.Model.Forcing.Closed.Basic
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-!
# Lemma 2.7 for the actual internally coded forcing
Here the conditions satisfy the native all-formula elementarity test.
The last theorem supplies the upstream ω-closure interface, including
for models with nonstandard ω.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    {k : Kind} {ω δ A W P R D : M.Domain} {names : List M.Domain}

theorem side_directed_2_7 (C : M.Models ZFC) (hw : M.IsOmega ω)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (side : SidePoset I k ω δ A W names P R)
    (sm : Small I k ω δ D) (inside : Sub M D P)
    (dir : ∀ X Y, M.mem X D → M.mem Y D →
      ∃ Z, M.mem Z D ∧ Entry_d M Z X R ∧ Entry_d M Z Y R) :
    ∃ J, M.mem J P ∧ ∀ X, M.mem X D → Entry_d M J X R := by
  let Z := ZFC.models_zf_l C
  by_cases ne : ∃ x, M.mem x D
  · have ok := fun X hx => (side.carrier X).mp (inside X hx)
    have d : DirectedOn M δ (V_d I) D := by
      intro X hx Y hy
      obtain ⟨U,hu,ux,uy⟩ := dir X Y hx hy
      exact ⟨U,hu,((side.graph U X).mp ux).2.2,((side.graph U Y).mp uy).2.2⟩
    have fam : DirectedFamily M D := by
      refine ⟨ne,?_⟩
      intro X Y hx hy
      obtain ⟨U,hu,ux,uy⟩ := d _ hx _ hy
      exact ⟨U,hu,ux.1,uy.1⟩
    obtain ⟨J,un⟩ := KP.exists_union (ZF.modelsKP Z) D
    have sj := small_union C hw above reg sm un (fun X hx => (ok _ hx).2.2)
    have jP := (side.carrier J).mpr (InternalCond.directedUnion I Z hw fam un ok sj)
    exact ⟨J,jP,fun X hx => (side.graph J X).mpr ⟨jP,inside X hx,d.bound un hx⟩⟩
  · obtain ⟨X,hx⟩ := side.inhabited
    exact ⟨X,hx,fun Y hy => (ne ⟨Y,hy⟩).elim⟩

variable (C : M.Models ZFC)
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I₀" => kp_pair_l K

theorem side_closed (hw : M.IsOmega ω)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal I₀ δ)
    (side : SidePoset I₀ k ω δ A W names P R) : Closed_d I₀ P R P ω := by
  let Z := ZFC.models_zf_l C
  have ord := hw.isOrdinal K
  intro f chain
  have fn := chain.1
  obtainₛ D, read := ⟪x ∈ P | ∃ i ∈ ω, entry_sat_l(i, x, f)⟫
  have hit (i x) (h : M.PairMember I₀ i x f) : M.mem x D :=
    (read x).mpr ⟨fn.output_mem_of_pairMember h, i, fn.input_mem_of_pairMember h, h⟩
  have fnD : M.IsSetFunctionFromTo I₀ f ω D := by
    refine ⟨fn.1, fn.2.1, ?_⟩
    intro i hi
    obtain ⟨x, _, h⟩ := fn.2.2 i hi
    exact ⟨x, hit i x h, h⟩
  have cnt := ZF.ordinal_image_bound_l I₀ Z ord
    (ZF.exists_inclusionInjection Z I₀ (fun _ h => h)) fnD (fun x hx => ((read x).mp hx).2)
  have small : Small I₀ k ω δ D := by
    cases k with
    | full => exact strict_of_bound Z reg.isCardinal above cnt
    | countable => exact cnt
  have inside : Sub M D P := fun x h => ((read x).mp h).1
  have refl (X : M.Domain) (hx : M.mem X D) : Entry_d M X X R :=
    (side.graph X X).mpr ⟨inside _ hx,inside _ hx,EndExt.refl _ _ _ _⟩
  have dir : ∀ X Y, M.mem X D → M.mem Y D →
      ∃ U, M.mem U D ∧ Entry_d M U X R ∧ Entry_d M U Y R := by
    intro X Y hx hy
    obtain ⟨_, i, hi, ix⟩ := (read X).mp hx
    obtain ⟨_, j, hj, jy⟩ := (read Y).mp hy
    have lower := chain_lower_l side.order Z hw chain
    rcases ord.compare_eq_l Z.1 hi hj with h | ij | ji
    · subst j
      cases fn.1.2 i X Y ix jy
      exact ⟨X,hx,refl _ hx,refl _ hx⟩
    · exact ⟨Y,hy,lower i j X Y ij ix jy,refl _ hy⟩
    · exact ⟨X,hx,refl _ hx,lower j i Y X ji jy ix⟩
  obtain ⟨J,hj,lower⟩ := side_directed_2_7 C hw above reg side small inside dir
  exact ⟨J,hj,fun eq => KP.mem_irrefl_d K P (eq ▸ hj),fun i x e => lower x (hit i x e)⟩

end UltimateL.CaptureModel
