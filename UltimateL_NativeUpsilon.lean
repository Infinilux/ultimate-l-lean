import UltimateL_RankTransfer
import UltimateL_GenericRealization

/-!
# The equality Υ in Lemma 2.17

In the application M is the collapsed model, D is the ground universe
and W the common outer universe.  κ is the collapse of λ⁺⁺, Θ a larger
ground cardinal.  Both sides of Υ use the very same *collapsed* κ.
We do not assume that the collapse fixes λ⁺⁺ or that κ is a cardinal in D.
-/
namespace UltimateL.RankTransfer
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal

universe u v w
variable {M : Structure.{u}} {D : Structure.{v}} {W : Structure.{w}}
  (z : M.Models ZF) (zD : D.Models ZF) (zW : W.Models ZF)
  {A κ ω : M.Domain} {B Θ ωD : D.Domain}
  (i : M.Domain → W.Domain) (ii : Function.Injective i)
  (fi : ∀ a y, W.mem y (i a) ↔ ∃ t, M.mem t a ∧ i t = y)
  (d : D.Domain → W.Domain) (di : Function.Injective d)
  (fd : ∀ a y, W.mem y (d a) ↔ ∃ t, D.mem t a ∧ d t = y)
local notation "I" => kp_pair_l (ZF.modelsKP z)
local notation "J" => kp_pair_l (ZF.modelsKP zD)

include zW ii fi di fd

/-- Rank absoluteness makes the two inclusions into a literal equality
of sets, not just an isomorphism between two copies. -/
theorem rank_eq (a : V_d I κ A) (b : V_d J Θ B) (same : i κ = d Θ)
    (forward : ∀ x, M.mem x A → ∃ y, d y = i x)
    (reverse : ∀ y, D.mem y B → ∃ x, i x = d y) :
    i A = d B := by
  have ord := (KP.kp_ord_image_l (ZF.modelsKP z) (ZF.modelsKP zW) i ii fi).mp (v_ordinal_l I a)
  obtain ⟨T,vt⟩ := ZF.v_exists_l _ zW ord
  have l := rk_image_mem_l z zW i ii fi a vt
  have r := rk_image_mem_l zD zW d di fd b (same ▸ vt)
  apply zW.1.eq_of_same_members
  intro t
  rw [fi,fd]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,eq⟩ := forward x hx
    exact ⟨y,(r y).mpr (eq.symm ▸ (l x).mp hx),eq⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,eq⟩ := reverse y hy
    exact ⟨x,(l x).mpr (eq.symm ▸ (r y).mp hy),eq⟩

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
include O g O' g' mi fm ni fn

/-- Υ from two ground windows and the two recovered generic sets.
Both extensions use the actual name quotient. -/
theorem upsilon (wf : WellFounded M.mem) (wfD : WellFounded D.mem)
    (hw : M.IsOmega ω) (above : M.mem ω κ) (card : M.IsCardinal I κ) (rank : V_d I κ A)
    (low : M.mem P A) (hwD : D.IsOmega ωD) (aboveD : D.mem ωD Θ)
    (cardD : D.IsCardinal J Θ) (rankD : V_d J Θ B) (lowD : D.mem Q B)
    (lt : W.mem (i κ) (d Θ))
    (inF : ∀ x, M.mem x A → ∃ u, n u = i x)
    (inE : ∀ x, D.mem x B → ∃ u, m u = d x)
    {G₀ : (F).Domain} (hg : ∀ y, W.mem y (n G₀) ↔ ∃ t, G t ∧ i t = y)
    {H₀ : (E).Domain} (hh : ∀ y, W.mem y (m H₀) ↔ ∃ t, H t ∧ d t = y) :
    ∃ c U : (E).Domain, ∃ c' U' : (F).Domain,
      Gval_d M P R P G κ c ∧ m c = i κ ∧ n c' = i κ ∧
      V_d IE c U ∧ V_d IF c' U' ∧ m U = n U' := by
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨q,hq⟩ := g'.inhabited
  obtain ⟨e,ec,ef,ei⟩ := check_map_l O z g hp
  obtain ⟨f,fc,ff,fi'⟩ := check_map_l O' zD g' hq
  have eg := (gval_check_map_l O z g hp e ec κ (e κ)).mpr rfl
  have efix := full_unique zW.1 wf (m ∘ e) i
    (image_full_comp_l e m ef fm) fi κ
  have ffix := full_unique zW.1 wfD (n ∘ f) d
    (image_full_comp_l f n ff fn) fd Θ
  change m (e κ) = i κ at efix
  change n (f Θ) = d Θ at ffix
  obtain ⟨c',lt',same⟩ := (fn (f Θ) _).mp (ffix.symm ▸ lt)
  have eo := (KP.kp_ord_image_l (ZF.modelsKP z) (ZF.modelsKP ZE) e ei ef).mp card.1
  have fo := (KP.kp_ord_image_l (ZF.modelsKP zD) (ZF.modelsKP ZF') f fi' ff).mp cardD.1
  obtain ⟨U,vu⟩ := ZF.v_exists_l IE ZE eo
  obtain ⟨U',vu'⟩ := ZF.v_exists_l IF ZF' (fo.mem lt')
  obtain ⟨T,vt⟩ := ZF.v_exists_l IF ZF' fo
  have forward := cardinal_cut z ZF' zW O g i ii fi m fm n ni fn hg inF
    wf hw above card rank low hp e ei ef ec vu
  have reverse := cardinal_cut zD ZE zW O' g' d di fd n fn m mi fm hh inE
    wfD hwD aboveD cardD rankD lowD hq f fi' ff fc vt
  have sub := ZF.v_mono_l IF ZF' vu' vt (fo.transitive.memberSubset lt')
  exact ⟨e κ,U,c',U',eg,efix,same,vu,vu',rank_eq ZE ZF' zW m mi fm n ni fn
    vu vu' (efix.trans same.symm) forward (fun y hy => reverse y (sub _ hy))⟩

end UltimateL.RankTransfer
