import UltimateL_PrelimRankNames
import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.SetTheory.InnerModel.RankAbsolute

/-! # Claim 2.17.3: moving forcing-name values into a second transitive ZF model.

For an ordinal cut Vκ, only containment of its members in the target,
not membership of Vκ in the target, is used. -/
namespace UltimateL.RankTransfer
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {D : Structure.{v}} {W : Structure.{w}}
  (z : M.Models ZF) {B R b p A κ ω : M.Domain} {G : M.Domain → Prop}
local notation "I" => kp_pair_l (ZF.modelsKP z)
local notation "E" => extension_l M z B R b G

theorem small_support (lim : M.IsLimitOrdinal κ) (vA : V_d I κ A)
    {τ} (name : Name_d M B τ) (τA : M.mem τ A) :
    ∃ S, M.mem S A ∧ M.mem τ S ∧ Supp_d M B S := by
  obtain ⟨S₀,t₀,s₀⟩ := name
  obtain ⟨β,C,bα,rankC,sub⟩ := (ZF.v_unfold_l I z vA τ).mp τA
  obtain ⟨γ,ga,bg⟩ := lim.2.2 β bα
  obtain ⟨V,vV⟩ := ZF.v_exists_l I z (lim.1.mem ga)
  have tv := v_subset_mem_l I vV (ZF.v_mem_l I z rankC vV bg) sub
  obtain ⟨S,read⟩ := KP.intersection_exists_d (ZF.modelsKP z) S₀ V
  have sA := v_subset_mem_l I vA (ZF.v_mem_l I z vV vA ga)
    (show M.MemberSubset S V from fun t ht => ((read t).mp ht).2)
  refine ⟨S,sA,(read τ).mpr ⟨t₀,tv⟩,?_⟩
  intro t ht p hp
  obtain ⟨t₁,t₂⟩ := (read t).mp ht
  obtain ⟨a,c,pair,ha,hc⟩ := s₀ t t₁ p hp
  exact ⟨a,c,pair,(read _).mpr ⟨ha,(rd_entry_transitive_l (v_transitive_l I vV) t₂
    (show Rd_entry_d a c t from ⟨p,pair,hp⟩)).1⟩,hc⟩

variable (zD : D.Models ZF) (zW : W.Models ZF) (O : Cond_order_d M B R b)
  (g : Generic_d M B R b G)
  (i : M.Domain → W.Domain) (ii : Function.Injective i)
  (fi : ∀ a y, W.mem y (i a) ↔ ∃ t, M.mem t a ∧ i t = y)
  (j : (extension_l M z B R b G).Domain → W.Domain)
  (fj : ∀ a y, W.mem y (j a) ↔ ∃ t, (extension_l M z B R b G).mem t a ∧ j t = y)
  (d : D.Domain → W.Domain) (di : Function.Injective d)
  (fd : ∀ a y, W.mem y (d a) ↔ ∃ t, D.mem t a ∧ d t = y)
  {h : D.Domain} (hH : ∀ y, W.mem y (d h) ↔ ∃ a, G a ∧ i a = y)
  (old : ∀ x, M.mem x A → ∃ a, d a = i x)
include zD zW O g ii fi fj di fd hH old

/-- Compute the value inside D from the low support and the generic set;
transport that recursion along d and compare with the forcing quotient. -/
theorem value (lim : M.IsLimitOrdinal κ) (vA : V_d I κ A)
    {τ} (acc : Acc M.mem τ) (low : M.mem τ A)
    {x : (E).Domain} (tx : Qval_d M B R b G τ x) : ∃ u, d u = j x := by
  obtain ⟨S,sA,ht,supp⟩ := small_support z lim vA (qval_name_l tx) low
  obtain ⟨S',es⟩ := old S sA
  obtain ⟨L,X,F,edges,ev⟩ := nv_eval_exists_l zD h S'
  obtain ⟨er,ev'⟩ := nv_eval_image_l zD zW d di fd edges ev
  rw [es] at er ev'
  have hits (q) : G q ↔ W.mem (i q) (d h) := by
    rw [hH]
    exact ⟨fun hq => ⟨q,hq,rfl⟩,fun ⟨a,ha,eq⟩ => ii eq ▸ ha⟩
  have subH : W.MemberSubset (d h) (i B) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := (hH y).mp hy
    exact (fi B _).mpr ⟨a,(g.proper a ha).1,rfl⟩
  have vb := nv_eval_generic_l z zW O g i ii fi j fj supp ht hits subH er ev' acc tx
  obtain ⟨u,_,eq⟩ := (fd X (j x)).mp (ev'.function.bound_l vb).2
  exact ⟨u,eq⟩

/-- The entire chosen rank in the *extension* is covered by D; no
assumption that the extension or the rank itself is a member of D. -/
theorem cardinal_cut (wf : WellFounded M.mem) (hw : M.IsOmega ω) (above : M.mem ω κ)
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
  exact value z zD zW O g i ii fi j fj d di fd hH old lim ground (wf.apply τ) hτ tx

end UltimateL.RankTransfer
