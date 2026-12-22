import UltimateL_NativeUpsilon
import UltimateL_PrelimRealization

/-!
# Internal version of rank comparison Υ

The only recursion on names used here is the well-founded recursion
*inside* ZF on a support. A realization must respect this recursion,
as supplied by Prelim.internal_realize. Arbitrary full maps without a
realization property need not agree in externally ill-founded models.
-/
namespace UltimateL.RankTransfer
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
universe u v w
variable {M : Structure.{u}} {D : Structure.{v}} {W : Structure.{w}}
section
variable (z : M.Models ZF) {B R b p A κ ω : M.Domain} {G : M.Domain → Prop}
local notation "I" => kp_pair_l (ZF.modelsKP z)
local notation "E" => extension_l M z B R b G

variable (zD : D.Models ZF) (zW : W.Models ZF) (O : Cond_order_d M B R b)
  (g : Generic_d M B R b G)
  (i : M.Domain → W.Domain) (ii : Function.Injective i)
  (fi : ∀ a y, W.mem y (i a) ↔ ∃ t, M.mem t a ∧ i t = y)
  (j : (extension_l M z B R b G).Domain → W.Domain)
  (d : D.Domain → W.Domain) (di : Function.Injective d)
  (fd : ∀ a y, W.mem y (d a) ↔ ∃ t, D.mem t a ∧ d t = y)
  {h : D.Domain} (hv : Evaluates M W B R b G i (d h) j)
  (old : ∀ x, M.mem x A → ∃ a, d a = i x)
include zD zW ii fi di fd hv old

theorem internal_value (lim : M.IsLimitOrdinal κ) (vA : V_d I κ A)
    {τ} (low : M.mem τ A)
    {x : (E).Domain} (tx : Qval_d M B R b G τ x) : ∃ u, d u = j x := by
  obtain ⟨S,sA,ht,supp⟩ := small_support z lim vA (qval_name_l tx) low
  obtain ⟨S',es⟩ := old S sA
  obtain ⟨L,X,F,edges,ev⟩ := nv_eval_exists_l zD h S'
  obtain ⟨er,ev'⟩ := nv_eval_image_l zD zW d di fd edges ev
  rw [es] at er ev'
  have mem := (image_member_l i ii fi).mpr ht
  obtain ⟨y,hy,vy⟩ := ev'.function.2.1 _ mem
  have eq := (hv S τ supp ht x tx y).mp ⟨mem,_,_,_,er,ev',vy⟩
  obtain ⟨u,_,du⟩ := (fd X y).mp hy
  exact ⟨u,du.trans eq⟩

include O g in
/-- The entire chosen rank in the *extension* is covered by D; no
assumption that the extension or the rank itself is a member of D. -/
theorem internal_cardinal_cut (hw : M.IsOmega ω) (above : M.mem ω κ)
    (card : M.IsCardinal I κ) (ground : V_d I κ A) (low : M.mem B A)
    (gp : G p) (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M p a t → Qval_d M B R b G t (e a))
    {Y : (E).Domain} (rank : V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O z g))) (e κ) Y) :
    ∀ x, (E).mem x Y → ∃ u, d u = j x := by
  have om := ZF.exists_inclusionInjection z I (card.1.transitive.memberSubset above)
  have lim := ZF.infiniteCardinal_isLimitOrdinal z I hw (ZF.omega_cardinal_l I z hw) ⟨card,om⟩
  intro x hx
  obtain ⟨τ,hτ,tx⟩ := (Prelim.cardinal_name_cover z hw above card ground low O g gp e ei ef ec
    rank x).mp hx
  exact internal_value z zD zW i ii fi j d di fd hv old lim ground hτ tx


end
section
variable (z : M.Models ZF) (zD : D.Models ZF) (zW : W.Models ZF)
  {A κ ω : M.Domain} {B Θ ωD : D.Domain}
  (i : M.Domain → W.Domain) (ii : Function.Injective i)
  (fi : ∀ a y, W.mem y (i a) ↔ ∃ t, M.mem t a ∧ i t = y)
  (d : D.Domain → W.Domain) (di : Function.Injective d)
  (fd : ∀ a y, W.mem y (d a) ↔ ∃ t, D.mem t a ∧ d t = y)
local notation "I" => kp_pair_l (ZF.modelsKP z)
local notation "J" => kp_pair_l (ZF.modelsKP zD)


variable {P R : M.Domain} {G : M.Domain → Prop} {Q S : D.Domain} {H : D.Domain → Prop}
  (O : Cond_order_d M P R P) (g : Generic_d M P R P G)
  (O' : Cond_order_d D Q S Q) (g' : Generic_d D Q S Q H)
local notation "E" => extension_l M z P R P G
local notation "F" => extension_l D zD Q S Q H
local notation "ZE" => preserves_zf_l O z g
local notation "ZF'" => preserves_zf_l O' zD g'
local notation "IE" => kp_pair_l (ZF.modelsKP (preserves_zf_l O z g))
local notation "IF" => kp_pair_l (ZF.modelsKP (preserves_zf_l O' zD g'))

variable (m : (extension_l M z P R P G).Domain → W.Domain)
    (mi : Function.Injective m)
    (fm : ∀ a y, W.mem y (m a) ↔ ∃ t, (extension_l M z P R P G).mem t a ∧ m t = y)
    (n : (extension_l D zD Q S Q H).Domain → W.Domain)
    (ni : Function.Injective n)
    (fn : ∀ a y, W.mem y (n a) ↔ ∃ t, (extension_l D zD Q S Q H).mem t a ∧ n t = y)
include zW ii fi di fd O g O' g' mi fm ni fn

/-- Υ from two ground windows and the two recovered generic sets.
Both extensions use the actual name quotient. -/
theorem internal_upsilon
    (mg : ∀ x y, Gval_d M P R P G x y → m y = i x)
    (ng : ∀ x y, Gval_d D Q S Q H x y → n y = d x)
    (hw : M.IsOmega ω) (above : M.mem ω κ) (card : M.IsCardinal I κ) (rank : V_d I κ A)
    (low : M.mem P A) (hwD : D.IsOmega ωD) (aboveD : D.mem ωD Θ)
    (cardD : D.IsCardinal J Θ) (rankD : V_d J Θ B) (lowD : D.mem Q B)
    (lt : W.mem (i κ) (d Θ))
    (inF : ∀ x, M.mem x A → ∃ u, n u = i x)
    (inE : ∀ x, D.mem x B → ∃ u, m u = d x)
    {G₀ : (F).Domain} (hg : Evaluates M W P R P G i (n G₀) m)
    {H₀ : (E).Domain} (hh : Evaluates D W Q S Q H d (m H₀) n) :
    ∃ c U : (E).Domain, ∃ c' U' : (F).Domain,
      Gval_d M P R P G κ c ∧ m c = i κ ∧ n c' = i κ ∧
      V_d IE c U ∧ V_d IF c' U' ∧ m U = n U' := by
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨q,hq⟩ := g'.inhabited
  obtain ⟨e,ec,ef,ei⟩ := check_map_l O z g hp
  obtain ⟨f,fc,ff,fi'⟩ := check_map_l O' zD g' hq
  have eg := (gval_check_map_l O z g hp e ec κ (e κ)).mpr rfl
  have efix := mg κ (e κ) eg
  have ffix := ng Θ (f Θ) ((gval_check_map_l O' zD g' hq f fc Θ (f Θ)).mpr rfl)
  obtain ⟨c',lt',same⟩ := (fn (f Θ) _).mp (ffix.symm ▸ lt)
  have eo := (KP.kp_ord_image_l (ZF.modelsKP z) (ZF.modelsKP ZE) e ei ef).mp card.1
  have fo := (KP.kp_ord_image_l (ZF.modelsKP zD) (ZF.modelsKP ZF') f fi' ff).mp cardD.1
  obtain ⟨U,vu⟩ := ZF.v_exists_l IE ZE eo
  obtain ⟨U',vu'⟩ := ZF.v_exists_l IF ZF' (fo.mem lt')
  obtain ⟨T,vt⟩ := ZF.v_exists_l IF ZF' fo
  have forward := internal_cardinal_cut z ZF' zW O g i ii fi m n ni fn hg inF
    hw above card rank low hp e ei ef ec vu
  have reverse := internal_cardinal_cut zD ZE zW O' g' d di fd n m mi fm hh inE
    hwD aboveD cardD rankD lowD hq f fi' ff fc vt
  have sub := ZF.v_mono_l IF ZF' vu' vt (fo.transitive.memberSubset lt')
  exact ⟨e κ,U,c',U',eg,efix,same,vu,vu',rank_eq ZE ZF' zW m mi fm n ni fn
    vu vu' (efix.trans same.symm) forward (fun y hy => reverse y (sub _ hy))⟩

end
end UltimateL.RankTransfer
