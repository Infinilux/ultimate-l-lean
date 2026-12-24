import UltimateL_WoodinSteelSharpTraceCollapse
/-! Constants and every ordinal in the actual collapse's transitive range.
The wellfounded argument takes place inside the outer model. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (ι : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
variable {S : M.Domain} (rangeS : ∀ y, La_d (M:=M) S y ↔ ∃ x, ι.map x=y)
variable {κ : N.Domain} {U : M.Domain} (ultra : Maximal_d (ℳ:=M) (ι.map κ) U)
local_alias "u" => trace_filter W Z ι ultra
local_alias "P" => nu_pred_structure_l J u W
variable (choice : TraceChoice W κ (fun A => M.mem (ι.map A) U))
variable (v : FullMap (P) M) (vals : ∀ s : Nu_rep_m J κ,
  TraceValue (M:=M) S (ι.map κ) U (ι.map s.graph) (v.map (nu_pred_class_l J u s)))

set_predicate TraceShift / traceShift_m (S κ U x y) in M using K, Z.1 :=
  ⟪∃ f, (∀ i ∈ κ, rd_entry0_sat_l(i,x,f)) ∧ TraceValue(S,κ,U,f,y)⟫

include vals choice rangeS in
theorem shift_reads {x : N.Domain} {y : M.Domain} :
    TraceShift (M:=M) S (ι.map κ) U (ι.map x) y ↔
      ∃ p, Nu_pred_image_d J u x p ∧ v.map p=y := by
  have ent := image_entry_iff_l ι.map ι.inj ι.full (KP.exists_pair K₀) Z.1
  constructor
  · rintro ⟨g,c,b⟩
    obtain ⟨s,rfl⟩ := value_rep W Z ι rangeS b
    refine ⟨_,⟨s,fun i ik => (ent _ _ _).mpr (c _ (ι.mem.mpr ik)),rfl⟩,?_⟩
    exact (value_compare W Z ι ultra (value_correct W Z ι rangeS ultra (trace_models_zf W u choice).1 _)
      (vals s) b).mp rfl
  · rintro ⟨_,⟨s,c,rfl⟩,rfl⟩
    refine ⟨ι.map s.graph,fun j jk => ?_,vals s⟩
    obtain ⟨i,ik,rfl⟩ := (ι.full κ j).mp jk
    exact (ent _ _ _).mp (c i ik)

include choice in
theorem shifted_ordinal {x : N.Domain} (ord : N.IsOrdinal x) {p : (P).Domain}
    (im : Nu_pred_image_d J u x p) : M.IsOrdinal (v.map p) := by
  let L := ZF.modelsKP (trace_models_zf W u choice)
  let ρ : Env N 1 := ⟨fun _ => x,fun _ => x⟩
  let τ : Env (P) 1 := ⟨fun _ => p,fun _ => p⟩
  exact (KP.kp_ord_image_l L K v.map v.inj v.full).mp ((KP.ord0_sat_l L τ .newest).mp
    ((trace_elementary W u choice (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) ρ τ
      (fun _ => im)).mpr ((KP.ord0_sat_l K₀ ρ .newest).mpr ord)))

include choice vals rangeS in
theorem collapse_covers_ordinals (tr : M.TransitiveSet S) {a : M.Domain} (oa : M.IsOrdinal a) :
    ∃ p, v.map p=a := by
  have ord_in {y} (oy : M.IsOrdinal y) : ∃ x, ι.map x=y :=
    (rangeS y).mp (la_ordinal_l S (ZF.models_kpi_l Z) tr oy)
  have abs (x : N.Domain) : N.IsOrdinal x ↔ M.IsOrdinal (ι.map x) := KP.kp_ord_image_l K₀ K ι.map ι.inj ι.full
  obtain ⟨a₀,rfl⟩ := ord_in oa
  obtain ⟨p,im⟩ := nu_pred_image_total_l J u W a₀
  have op := shifted_ordinal W Z ι ultra choice v ((abs _).mpr oa) im
  rcases oa.trichotomy Z.1 op (KP.difference_exists_d K) (KP.intersection_exists_d K _ _) with eq|lt|gt
  · exact ⟨p,(Z.1.eq_of_same_members _ _ eq).symm⟩
  · obtain ⟨q,_,h⟩ := (v.full p _).mp lt
    exact ⟨q,h⟩
  let κₒ := ι.map κ
  obtain ⟨V,tc⟩ := ZF.tc_exists_l I Z (ι.map a₀)
  obtainₛ B,read := ⟪x ∈ V | KP.ord0_sat_l(x) ∧ ∃ y ∈ x, TraceShift(S,κₒ,U,x,y)⟫
  obtain ⟨x,xb,low⟩ := KP.mem_minimal_exists_d K ⟨ι.map a₀,(read _).mpr
    ⟨tc.2.1,oa,_,gt,(shift_reads W Z ι rangeS ultra choice v vals).mpr ⟨p,im,rfl⟩⟩⟩
  obtain ⟨xv,ox,y,yx,h⟩ := (read x).mp xb
  obtain ⟨x₀,rfl⟩ := ord_in ox
  obtain ⟨q,iq,rfl⟩ := (shift_reads W Z ι rangeS ultra choice v vals).mp h
  have oy := ox.mem yx
  obtain ⟨y₀,eq⟩ := ord_in oy
  obtain ⟨r,ir⟩ := nu_pred_image_total_l J u W y₀
  have ny : N.mem y₀ x₀ := ι.mem.mp (eq.symm ▸ yx)
  have ry := v.mem.mpr ((nu_pred_image_member_l J u ir iq).mpr ny)
  exact (low _ ((read _).mpr ⟨tc.1 _ xv _ yx,oy,_,ry,
    eq ▸ (shift_reads W Z ι rangeS ultra choice v vals).mpr ⟨r,ir,rfl⟩⟩) yx).elim

end UltimateL.Intro.RankMarker.SteelCaseTwo
