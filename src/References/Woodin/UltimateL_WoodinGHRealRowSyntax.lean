import UltimateL_WoodinGHTraceGraph

/-! Real-row assertions over a selected graph can be expressed over
HC with E as the only predicate. The transitive range is countable
because the enumerating function is itself hereditarily countable. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhGroundRow / ghGroundRow_m (c i h T w f g a x) in M :=
  ⟪(∀ u ∈ T, ∀ v ∈ u, v ∈ T) ∧ Fn0_d(w,T,h) ∧
    (∀ u ∈ T, ∃ j ∈ w, rd_entry0_sat_l(j,u,h)) ∧ rd_entry0_sat_l(i,x,h) ∧
      Fn0_d(w,w,c) ∧ GhPackedRow(w,f,g,c,i,a)⟫

theorem ghGroundRow_delta {n} (c i h T w f g a x : Term n) :
    (ghGroundRow_m c i h T w f g a x).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem _ _))) (.conj (fn0_delta_l ..)
    (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (.conj (rd_entry0_delta_l ..)
      (.conj (fn0_delta_l ..) (ghPackedRow_delta ..)))))

/-- Slots are ω, f, g, the proposed name a and the literal real x. -/
noncomputable def ghRealRowHC : Kh_form_m 5 :=
  .existsE (.existsE (.existsE (.existsE (.conj
    (Kh_form_m.of_formula_l (ghGroundRow_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8))
      (ghGroundRow_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl))
    (kh_rename_m (.conj hc_anchor_atoms_m hc_anchor_exhaust_m)
      (fun i => [4,5,6,2,0].get i))))))

set_option maxHeartbeats 1000000 in
theorem gh_real_row_hc_truth (p : GhNameQueryData Z)
    (ct : p.HC = Kh_counted_d p.ω) (idx : Kc_index_d J p.ω p.f p.g)
    {a x : M.Domain} (ah : p.HC a) (xh : p.HC x) :
    Kh_truth_d p.E p.HC ghRealRowHC (fun i => [p.ω,p.f,p.g,a,x].get i) ↔
      GhRealRow Z p.ω p.R p.P a x := by
  let v : Fin 5 → M.Domain := fun i => [p.ω,p.f,p.g,a,x].get i
  let u (T h i c : M.Domain) : Fin 9 → M.Domain :=
    Fin.cases c (Fin.cases i (Fin.cases h (Fin.cases T v)))
  let ψ : Formula 1 9 := ghGroundRow_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
  have cl : ψ.FreeClosed := ghGroundRow_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have base (T h i c) (tH : p.HC T) (hH : p.HC h) (iH : p.HC i) (cH : p.HC c) :
      Kh_truth_d p.E p.HC (Kh_form_m.of_formula_l ψ cl) (u T h i c) ↔
        GhGroundRow c i h T p.ω p.f p.g a x := by
    have own : ∀ j, p.HC (u T h i c j) :=
      Fin.cases cH (Fin.cases iH (Fin.cases hH (Fin.cases tH (Fin.cases p.wH
        (Fin.cases p.fH (Fin.cases p.gH (Fin.cases ah (Fin.cases xh (fun j => j.elim0)))))))))
    exact (kh_delta0_truth_l Z.1 p.E p.trans ψ cl (ghGroundRow_delta ..) _ own p.wH).trans
      (ghGroundRow_sat_l Z.1 ⟨u T h i c,fun _ => p.ω⟩ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8))
  have chart (T h i c) :
      Kh_truth_d p.E p.HC (kh_rename_m (.conj hc_anchor_atoms_m hc_anchor_exhaust_m)
        (fun j => [4,5,6,2,0].get j)) (u T h i c) ↔
        Kh_truth_d p.E p.HC hc_anchor_atoms_m (fun j => [p.ω,p.f,p.g,h,c].get j) ∧
        Kh_truth_d p.E p.HC hc_anchor_exhaust_m (fun j => [p.ω,p.f,p.g,h,c].get j) := by
    have eq : (u T h i c) ∘ (fun j : Fin 5 => [4,5,6,2,0].get j) =
        fun j => [p.ω,p.f,p.g,h,c].get j := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    rw [kh_rename_truth_l,eq]
    rfl
  constructor
  · rintro ⟨T,tH,h,hH,i,iH,c,cH,pass,hit⟩
    obtain ⟨tr,fn,onto,ix,cf,ra⟩ := (base T h i c tH hH iH cH).mp pass
    obtain ⟨C,cF,read⟩ := gh_decode_packed_chart Z p.real idx cf
    have ff := fn0_function_l (ZF.modelsKP Z) fn
    have cert := (hc_anchor_chart_truth_from_array Z p hH cH ff onto cF read).mp
      ((chart T h i c).mp hit)
    exact ⟨T,h,C,i,tr,ct ▸ hH,cert,ix,(read i a).mpr ⟨ff.input_mem_of_pairMember ix,ra⟩⟩
  · rintro ⟨T,h,C,i,tr,small,m,ix,ia⟩
    obtain ⟨c,cr,read⟩ := gh_encode_packed_chart Z p.real idx m.names
    have cH := p.cover c cr
    have hH : p.HC h := ct.symm ▸ small
    have tH : p.HC T := ct.symm ▸ gh_counted_range Z p.real.1 small m.onto
    obtain ⟨iw,ra⟩ := (read i a).mp ia
    have iH := p.trans _ p.wH _ iw
    exact ⟨T,tH,h,hH,i,iH,c,cH,(base T h i c tH hH iH cH).mpr
      ⟨tr,fn0_of_function_l (ZF.modelsKP Z) m.ground,m.onto,ix,
        fn0_of_function_l (ZF.modelsKP Z) ((p.real.2 c).mp cr),ra⟩,
      (chart T h i c).mpr ((hc_anchor_chart_truth_from_array Z p hH cH m.ground m.onto m.names read).mpr m)⟩

attribute [irreducible] ghRealRowHC
#print axioms gh_real_row_hc_truth
end UltimateL.Intro.RankMarker
