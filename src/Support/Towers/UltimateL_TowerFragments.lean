import UltimateL_SharedCuts
import YesMetaZFC.SetTheory.Stationary.CountableGeneric
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBoundedSequence

/-! # Genuine countable tower restrictions
Adapt the seed argument from YesMetaZFC's Stationary.CountableGeneric
to an upper *countable* tower. The upper countability condition is needed
both for choosing the lower stage and for lifting low conditions.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem hit_lift {b z q U t : M.Domain} (cap : Sp_inter_d (M:=M) U z q)
    (low : ∀ r, M.mem r b → M.MemberSubset r U) (hit : Ch_hit_d b q t) :
    Ch_hit_d b z t := by
  refine ⟨fun x hx => ((cap x).mp (hit.1 x hx)).1, hit.2.1, ?_⟩
  exact fun r hr x hx xz => hit.2.2 r hr x hx ((cap x).mpr ⟨xz,low r hr x hx⟩)

private set_predicate Hit_d / hit_m (D z b) in M :=
  ⟪b ∈ D ∧ b ∈ z ∧ ∃ t ∈ b, Ch_hit_d(b,z,t)⟫

section Restrict
variable {ω m W P R : M.Domain} {G : M.Domain → Prop}
  (hw : M.IsOmega ω) (rank : V_d I m W)
  (carrier : Ct_carrier_d I ω W P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (g : Generic_d M P R P G)
include hw rank carrier order g

/-- Every predense set captured on an accepted upper countable condition is met. -/
theorem ct_accept_captured {a U D : M.Domain} (ga : G a) (ua : M.IsUnionOf U a)
    (inside : M.mem D U) (legal : M.MemberSubset D P)
    (low : ∀ b, M.mem b D → ∀ r, M.mem r b → M.MemberSubset r U)
    (cap : ∀ X, M.mem X a → M.mem D X → Ch_capture_d D X) :
    ∃ b, M.mem b D ∧ G b := by
  have refines := Ct_carrier_d.refines_l I carrier
  obtain ⟨c,gc,ca,fine⟩ := ft_generic_fine_l Z hw rank refines order g ga ua inside
  obtain ⟨X,_,uc,_⟩ := (refines.valid _ (g.proper _ gc).1).2
  obtain ⟨ux,proj⟩ := ft_le_read_l Z.1 uc ua ca
  let ρ : Env M 1 := ⟨fun _ => D, fun _ => D⟩
  let φ : BinarySchema 1 := { code := closedₛ hit_m (.bound 2) (.bound 1) .newest }
  have sat z b : φ.denote ρ z b ↔ M.mem b D ∧ M.mem b z ∧
      ∃ t, M.mem t b ∧ Ch_hit_d b z t := by
    simp only [φ,schema_eval,hit_sat_l,Hit_d]
    rfl
  obtain ⟨f,hf,his⟩ := ZFC.uniformize_formula_l I C φ ρ (X := c) (Y := X) (by
    intro z hz
    obtain ⟨q,hq,cut⟩ := proj z hz
    obtain ⟨b,bd,bq,t,ht,hit⟩ := cap q hq ((cut D).mpr ⟨fine _ hz,inside⟩)
    have ⟨bz,bu⟩ := (cut b).mp bq
    exact ⟨b,ux _ bu,(sat z b).mpr ⟨bd,bz,t,ht,hit_lift cut (low b bd) hit⟩⟩)
  obtain ⟨d,gd,dc,b,_,con⟩ := ft_generic_normal_l C hw rank refines order g gc uc hf
    (fun z b e => ((sat z b).mp (his z b e)).2.1)
  obtain ⟨Y,_,ud,stat⟩ := (refines.valid _ (g.proper _ gd).1).2
  obtain ⟨x,hx⟩ := stat.2.2.1
  obtain ⟨q,_,_,qb⟩ := con x hx
  have bd := ((sat q b).mp (his q b qb)).1
  have bp := legal b bd
  obtain ⟨B,_,ub,_⟩ := (refines.valid b bp).2
  have bx : M.MemberSubset B X := by
    intro v hv
    obtain ⟨r,hr,vr⟩ := (ub v).mp hv
    exact ux v (low b bd r hr v vr)
  refine ⟨b,bd,g.upward d b gd bp ((order d b).mpr ⟨(g.proper _ gd).1,bp,?_⟩)⟩
  refine ⟨Y,B,ud,ub,fun v hv => (ft_le_read_l Z.1 ud uc dc).1 v (bx v hv),?_⟩
  intro z hz
  obtain ⟨q,_,cut,qb⟩ := con z hz
  obtain ⟨_,_,t,ht,hit⟩ := (sat q b).mp (his q b qb)
  have zh := hit_lift cut (fun r hr v hv => ux v (low b bd r hr v hv)) hit
  refine ⟨t,ht,fun v => ⟨fun hv => ⟨zh.1 v hv,(ub v).mpr (zh.2.1 v hv)⟩,?_⟩⟩
  rintro ⟨vz,vB⟩
  obtain ⟨r,hr,vr⟩ := (ub v).mp vB
  exact zh.2.2 r hr v vr vz

/-- Restrict a countable-tower generic through an SH14 condition. -/
theorem ct_restrict_sh14 {a U K η i κ V Q S : M.Domain}
    (ga : G a) (ua : M.IsUnionOf U a) (members : ∀ X, M.mem X a → Sh14_d I ω η U X)
    (power : M.IsPowerSetOf U K) (edge : Rd_entry_d i κ η) (limit : M.IsLimitOrdinal κ)
    (low : V_d I κ V) (sub : M.MemberSubset V K) (above : M.MemberSubset V W)
    (small : Ct_carrier_d I ω V Q)
    (read : ∀ p q, Entry_d M p q S ↔ M.mem p Q ∧ M.mem q Q ∧ Ft_le_d (M := M) p q) :
    Generic_d M Q S Q (fun p => M.mem p Q ∧ G p) := by
  have qp : M.MemberSubset Q P := by
    intro b hb
    obtain ⟨⟨bv,cond⟩,count⟩ := (small b).mp hb
    exact (carrier b).mpr ⟨⟨above b bv,cond⟩,count⟩
  have common {p q} (hp : M.mem p Q) (hq : M.mem q Q) (gp : G p) (gq : G q) :
      ∃ b, M.mem b Q ∧ G b ∧ Ft_le_d b p ∧ Ft_le_d b q := by
    obtain ⟨d,gd,dp,dq⟩ := ft_generic_common_l order g gp gq
    have hd := (g.proper _ gd).1
    obtain ⟨b,hb,db,bp,bq⟩ := ct_common_refine_l I Z hw limit low
      ((small p).mp hp) ((small q).mp hq) ((carrier d).mp hd).1 dp dq
    have bq' := (small b).mpr hb
    have bp' := qp b bq'
    exact ⟨b,bq',g.upward d b gd bp' ((order d b).mpr ⟨hd,bp',db⟩),bp,bq⟩
  have meet {D} (h : M.MemberSubset D Q) (dense : Ct_predense_d I ω V D) :
      ∃ b, M.mem b D ∧ G b := by
    have dv : M.MemberSubset D V := fun b hb => ((small b).mp (h b hb)).1.1
    apply ct_accept_captured C hw rank carrier order g ga ua
      ((power D).mpr (fun b hb => sub b (dv b hb))) (fun b hb => qp b (h b hb))
    · intro b hb r hr x hx
      have tr := v_transitive_l I low
      have xv := tr r (tr b (dv b hb) r hr) x hx
      exact (power x).mpr (fun y hy => sub y (tr x xv y hy))
    · intro X hX hD
      exact (members X hX).2.2.2 i κ V D edge low hD dv dense
  refine ⟨fun p hp => ⟨hp.1,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ hp.1)⟩,
    meet (fun _ h => h) (ct_predense_carrier_l I small),?_,?_,?_⟩
  · intro p q hp hq pq
    exact ⟨hq,g.upward p q hp.2 (qp q hq)
      ((order p q).mpr ⟨qp p hp.1,qp q hq,((read p q).mp pq).2.2⟩)⟩
  · intro p q hp hq
    obtain ⟨b,hb,gb,bp,bq⟩ := common hp.1 hq.1 hp.2 hq.2
    exact ⟨b,⟨hb,gb⟩,(read b p).mpr ⟨hb,hp.1,bp⟩,(read b q).mpr ⟨hb,hq.1,bq⟩⟩
  · intro p hp D dense
    obtain ⟨A,pred,law⟩ := ct_relative_predense_l I Z small read hp.1 dense
    obtain ⟨q,hq,gq⟩ := meet (fun y hy => ((law y).mp hy).1) pred
    obtain ⟨h,hd|bad⟩ := (law q).mp hq
    · exact ⟨q,⟨h,gq⟩,hd⟩
    obtain ⟨b,hb,_,bp,bq⟩ := common hp.1 h hp.2 gq
    exact (bad ⟨b,(small b).mp hb,bp,bq⟩).elim

end Restrict
