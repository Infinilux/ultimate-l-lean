import UltimateL_WoodinDerivedCofinalStrength
import UltimateL_WoodinDerivedHCUnion

/-! # One genuinely strong collapse height for a finite row of HC parameters

Fix one actual ordinary collapse generic. Above any prescribed height
one can capture an entire finite row of endpoint HC parameters in a
literal earlier collapse. The same earlier height is the critical point
of rank-strength witnesses for every further demand below δ.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ k P R : M.Domain} {G : M.Domain → Prop}
local_alias "E" => extension_l M Z P R P G

theorem strong_stage_captures_hc_row
    (e : FullMap M E) (high : Levy Z w δ k P R) (gen : Generic_d M P R P G)
    (ground : ∀ a, Gval_d M P R P G a (e.map a))
    (hw : M.IsOmega w) (sc : Intro.SupercompactAt I δ) (pc : Wd_proper_d I)
    {γ : M.Domain} (gδ : M.mem γ δ)
    {n : Nat} (x : Fin n → E.Domain) (hc : ∀ i, Kh_counted_d (e.map w) (x i)) :
    ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C e,
      M.mem γ s.α ∧ (∀ i, s.hc (x i)) ∧
      ∃ X A, V_d I δ X ∧ M.MemberSubset A X ∧ ∀ ν, M.mem ν δ →
        ∃ L T V N U B i p, M.mem L δ ∧ M.mem s.α L ∧ M.mem ν L ∧
          M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧ V_d I L V ∧
          Wd_closed_strength_d Z w s.α L X T A V N U B i p := by
  obtain ⟨w₀,_,hw₀,wd,reg,sl,_,_⟩ := UltimateL.Sealing.SC.woodin (C:=C) sc pc
  have wδ : M.mem w δ := hw₀.eq_l Z.1 hw ▸ wd
  let o := reg.isCardinal.1
  let ZE := preserves_zf_l (Levy.poset Z high) Z gen
  have bound : ∀ {m : Nat} (v : Fin m → E.Domain), (∀ i, Kh_counted_d (e.map w) (v i)) →
      ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C e, M.MemberSubset γ s.α ∧ ∀ i, s.hc (v i) := by
    intro m
    induction m with
    | zero =>
      intro _ _
      obtain ⟨s,eq⟩ := ordinary_hc_stage_exists_at C e high gen ground hw o gδ
      exact ⟨s,fun _ h => eq.symm ▸ h,fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro v h
      obtain ⟨s,gs,hs⟩ := ih (fun i => v i.succ) (fun i => h i.succ)
      obtain ⟨α,aδ,K,P₀,R₀,low,g,j,i,jg,sq,y,hy,eq⟩ :=
        (hc_union_at_inaccessible C high gen e ground hw wδ reg sl (v 0)).mp (h 0)
      let t : OrdinaryHCStage (w:=w) (δ:=δ) C e := ⟨α,aδ,K,P₀,R₀,low,g,j,i,jg,sq⟩
      have h0 : t.hc (v 0) := ⟨y,hy,eq⟩
      have up (ab : M.MemberSubset s.α t.α) : M.MemberSubset γ t.α ∧ ∀ p, t.hc (v p) :=
        ⟨fun _ h' => ab _ (gs _ h'),Fin.cases h0 (fun l => s.hc_mono t ZE o ab hw _ (hs l))⟩
      have down (ba : M.MemberSubset t.α s.α) : ∀ p, s.hc (v p) :=
        Fin.cases (t.hc_mono s ZE o ba hw _ h0) hs
      rcases o.compare_eq_l Z.1 s.lt t.lt with st | st | ts
      · exact ⟨t,up (fun _ h' => st ▸ h')⟩
      · exact ⟨t,up ((o.mem t.lt).transitive.memberSubset st)⟩
      · exact ⟨s,gs,down ((o.mem s.lt).transitive.memberSubset ts)⟩
  obtain ⟨b,gb,bx⟩ := bound x hc
  obtain ⟨w₁,X,A,κ,hw₁,vX,sub,bk,kδ,all⟩ := cofinal_rank_strength_for_steel C sc pc b.lt
  obtain ⟨s,eq⟩ := ordinary_hc_stage_exists_at C e high gen ground hw o kδ
  have bs : M.mem b.α s.α := eq.symm ▸ bk
  have incl := (o.mem s.lt).transitive.memberSubset bs
  have gs : M.mem γ s.α := by
    rcases o.compare_eq_l Z.1 gδ b.lt with eg | lt | gt
    · exact eg.symm ▸ bs
    · exact (o.mem s.lt).transitive b.α bs γ lt
    · exact False.elim (o.wellOrder.linear.irrefl b.α b.lt (gb _ gt))
  exact ⟨s,gs,fun l => b.hc_mono s ZE o incl hw _ (bx l),X,A,vX,sub,by
    rw [eq,← hw₁.eq_l Z.1 hw]; exact all⟩

#print axioms strong_stage_captures_hc_row
end UltimateL.Intro.WeakCollapse
