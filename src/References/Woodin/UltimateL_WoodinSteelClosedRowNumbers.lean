import UltimateL_WoodinSteelClosedPool
import UltimateL_WoodinSteelPointwisePool

/-! Uniform indices for the actual pointwise measures of closed Steel windows.
The injection on the source is chosen once, not independently at each height.
No ambient maximality of the copied measures is asserted. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem copy_index {N : Structure.{u}} (W : N.Models ZF)
    {source target ω h d : N.Domain}
    (bi : N.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP W)) h source target)
    (code : N.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP W)) d source ω) :
    ∃ d', N.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP W)) d' target ω ∧
      ∀ a b, Rd_entry_d a b h → ∀ n, Rd_entry_d b n d' ↔ Rd_entry_d a n d := by
  let J := kp_pair_l (ZF.modelsKP W)
  obtain ⟨t,it,invert⟩ := ZF.exists_inverseBijectionWithPairs W J bi
  obtain ⟨d',f,law⟩ := ZF.exists_compositionFunction W J it.1.1 code.1
  refine ⟨d',⟨f,?_⟩,?_⟩
  · intro x y n xn yn
    obtain ⟨_,a,xa,an⟩ := (law x n).mp xn
    obtain ⟨_,b,yb,bn⟩ := (law y n).mp yn
    obtain rfl := code.2 a b n an bn
    exact it.1.2 x y a xa yb
  · intro a b ab n
    have ba := (invert b a).mpr ab
    refine (law b n).trans ⟨?_,fun an => ⟨it.1.1.input_mem_of_pairMember ba,a,ba,an⟩⟩
    rintro ⟨_,a',ba',h⟩
    exact (it.1.1.1.2 b a' a ba' ba) ▸ h

variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
variable (e : FullMap M E)

include hi g in
/-- The lower-stage code for each old row is literally the code of each
of its later copies, even though the embedding and pointwise image vary
with the height. The original tree tag and closed strength data hold on
these same witnesses. -/
theorem steel_closed_windows_share_row_numbers
    {Q T η : M.Domain} (hw : M.IsOmega w) (wd : Woodin_d I δ) (ηδ : M.mem η δ)
    (eg : ∀ a, Gval_d M P U P G a (e.map a)) :
    ∃ X A κ pool, V_d I δ X ∧ M.mem η κ ∧ M.mem κ δ ∧
      CompletePool (M:=M) w κ pool ∧ ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C e,
        M.mem κ s.α ∧
        let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))
        ∃ d, s.model.IsSetInjectionFromTo J d (s.j.map pool) (s.j.map w) ∧
        ∀ ν, M.mem ν δ → ∃ L R V N S B i k, M.mem L δ ∧ M.mem κ L ∧
          M.mem ν L ∧ M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧
          V_d I L V ∧ Wd_closed_strength_d Z w κ L X R A V N S B i k ∧
          (∀ r p, M.mem r V → KPair_d M r w p →
            (M.mem r B ↔ ColumnNode (M:=M) w δ Q T p)) ∧
          ∃ Y h : M.Domain, M.IsSetBijectionFromTo I h pool Y ∧
          (∀ b, M.mem b Y ↔ ∃ a, M.mem a pool ∧ Rd_entry_d a b i) ∧
          ∃ d', s.model.IsSetInjectionFromTo J d' (s.j.map Y) (s.j.map w) ∧
            ∀ a b, M.mem a pool → Rd_entry_d a b i →
              ∀ n, Rd_entry_d (s.j.map b) n d' ↔ Rd_entry_d (s.j.map a) n d := by
  obtain ⟨X,A,κ,pool,rank,above,below,complete,s,ks,⟨d,code⟩,windows⟩ :=
    steel_closed_reflecting_pool C hi g e hw wd ηδ eg (Q:=Q) (T:=T)
  obtain ⟨ω,_,how,wo,reg,_,_,_⟩ := wd
  have wδ : M.mem w δ := how.eq_l Z.1 hw ▸ wo
  have sub := (v_transitive_l I rank).memberSubset
    (complete_pool_rank Z hw wδ reg.isLimitOrdinal rank below complete)
  let W := ZFC.models_zf_l s.zfc
  refine ⟨X,A,κ,pool,rank,above,below,complete,s,ks,d,code,?_⟩
  intro ν hv
  obtain ⟨L,R,V,N,S,B,i,k,lδ,kL,vL,regL,slL,rankL,cert,tags⟩ := windows ν hv
  obtain ⟨_,_,_,_,_,_,im⟩ := cert.embedding
  obtain ⟨Y',h',bij',range',checked,edge,_⟩ :=
    checked_pointwise_pool_numbered C W s.j hw im.1 sub ⟨d,code⟩
  obtain ⟨d',cd,reads⟩ := copy_index W checked code
  exact ⟨L,R,V,N,S,B,i,k,lδ,kL,vL,regL,slL,rankL,cert,tags,Y',h',bij',range',
    d',cd,fun a b am ab => reads _ _ ((edge a b).mpr ⟨am,ab⟩)⟩

#print axioms steel_closed_windows_share_row_numbers
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
