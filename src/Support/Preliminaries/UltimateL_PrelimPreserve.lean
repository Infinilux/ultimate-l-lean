import UltimateL_PrelimReflect
import UltimateL_PrelimRankNames
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal
import YesMetaZFC.Model.Forcing.Proper.Generic.Countable

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (c : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l c
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
variable {ω μ α β γ τ W V B R z b : M.Domain} {G : M.Domain → Prop}

include c in
theorem pair_cap (ord : M.IsOrdinal μ) (a : M.mem α μ) (b : M.mem β μ) :
    ∃ σ, M.mem σ μ ∧ (α = σ ∨ M.mem α σ) ∧ (β = σ ∨ M.mem β σ) := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord.mem a) (ord.mem b) with e|h|h
  · exact ⟨β,b,.inl e,.inl rfl⟩
  · exact ⟨β,b,.inr h,.inl rfl⟩
  · exact ⟨α,a,.inl rfl,.inr h⟩

theorem intermediate (strong : M.IsStrongLimitCardinal I μ) (above : M.mem ω μ)
    (a : M.mem α μ) (bv : M.mem B V) (rank : V_d I μ V) :
    ∃ κ W, M.mem κ μ ∧ M.IsCardinal I κ ∧ M.mem ω κ ∧
      M.mem α κ ∧ V_d I κ W ∧ M.mem B W := by
  obtain ⟨β,rb⟩ := ZF.rk_exists_l I Z B
  have ord := strong.1.1
  obtain ⟨η,ημ,aη,bη⟩ := pair_cap c ord a ((ZF.rk_mem_l I Z rb rank).mp bv)
  obtain ⟨ρ,ρμ,ηρ,wρ⟩ := pair_cap c ord ημ above
  obtain ⟨κ,sk,_⟩ := ZF.cardinalSuccessor_existsUnique Z I (ord.mem ρμ)
  have lt := successor_below c strong ρμ sk
  have tr {u v} (h : u = v ∨ M.mem u v) (hv : M.mem v κ) : M.mem u κ :=
    h.elim (fun e => e.symm ▸ hv) (fun l => sk.1.1.transitive v hv _ l)
  have ηκ := tr ηρ sk.2.1
  obtain ⟨W,r⟩ := ZF.v_exists_l I Z sk.1.1
  exact ⟨κ,W,lt,sk.1,tr wρ sk.2.1,tr aη ηκ,r,(ZF.rk_mem_l I Z rb r).mpr (tr bη ηκ)⟩

theorem RankSmall.cut (lim : M.IsLimitOrdinal μ) (r : V_d I μ V)
    (h : RankSmall I μ) : CutSmall I μ V := by
  intro x xv
  obtain ⟨α,W,lt,rw,xw⟩ := (ZF.v_limit_mem_l I Z r lim.2.2 x).mp xv
  obtain ⟨γ,hγ,g,hg⟩ := h lt rw
  obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection Z I ((v_transitive_l I rw).memberSubset xw)
  exact ⟨γ,hγ,ZF.exists_compositionInjection Z I hf hg⟩

variable (O : Cond_order_d M B R z) (g : Generic_d M B R z G) (gb : G b)
local notation "E" => extension_l M (ZFC.models_zf_l c) B R z G
local notation "ZE" => preserves_zf_l O (ZFC.models_zf_l c) g
local notation "IZ" => kp_pair_l (ZF.modelsKP (preserves_zf_l O (ZFC.models_zf_l c) g))

include gb in
/-- The small forcing argument for a possibly singular cut μ. At each
α < μ use a larger uncountable *ground* cardinal κ below μ to bound
the rank of all the relevant names, and apply the actual valuation graph
cardinality estimate to V_κ. No global preservation by H is needed. -/
theorem preserved_cut (hw : M.IsOmega ω) (above : M.mem ω μ)
    (lim : M.IsLimitOrdinal μ) (rank : V_d I μ V)
    (small : RankSmall I μ) (low : M.mem B V)
    (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a)) :
    (E).IsOmega (e ω) ∧ (E).mem (e ω) (e μ) ∧ (E).IsCardinal IZ (e μ) ∧
      RankSmall IZ (e μ) := by
  have cut : CutSmall I μ V := small.cut c lim rank
  have strong := cut.strong c rank lim
  obtain ⟨ν,hν,bν⟩ := cut low
  refine ⟨image_omega_kp_l e ei ef Z (ZF.modelsKP ZE) hw,
    (image_member_l e ei ef).mpr above,
    small_cardinal_l O c g hw above hν bν gb e ei ef ec strong.1,?_⟩
  intro a Y am ry
  obtain ⟨α,lt,rfl⟩ := (ef μ a).mp am
  obtain ⟨κ,W,hκ,card,wk,ak,rw,low'⟩ := intermediate c strong above lt low rank
  have ek := image_ordinal_l e ei ef Z.1 (internal_foundation_l O Z g) card.1
  obtain ⟨P,rp⟩ := ZF.v_exists_l IZ ZE ek
  obtain ⟨γ,gm,wg⟩ := small hκ rw
  obtain ⟨f,hf⟩ := ng_cardinal_bound_l O Z g (Y:=P) gb (lim.1.mem gm) wg
    (cardinal_name_cover Z hw wk card rw low' O g gb e ei ef ec rp) e ei ef ec
  have yp := ZF.v_mono_l IZ ZE ry rp (ek.transitive _ ((image_member_l e ei ef).mpr ak))
  obtain ⟨j,hj⟩ := ZF.exists_inclusionInjection ZE IZ yp
  exact ⟨e γ,(image_member_l e ei ef).mpr gm,ZF.exists_compositionInjection ZE IZ hj hf⟩

end UltimateL.Prelim
