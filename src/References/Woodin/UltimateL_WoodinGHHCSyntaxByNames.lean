import UltimateL_WoodinGHFullRealCollapse

/-! Specialize HC real-language compilation to a given exact code
recovery theorem. The only call site is the genuine full-real relative
model, where code recovery does not assume dependent choice. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal Descriptive Pmax
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem gh_hc_compile_by_actual_names {ω z A B}
    (hw : M.IsOmega ω) (hz : ∀ a, ¬ M.mem a z) (zw : M.mem z ω)
    (Breal : ∀ a, M.mem a B ↔ Fn0_d ω ω a)
    (recover : ∀ {f g b}, Kc_index_d J ω f g → M.mem b B →
      Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i) →
      ∃ x, Kh_counted_d ω x ∧ Kh_name_d ω z f g b x)
    (sub : M.MemberSubset A B) {n m} (φ : Kh_form_m n) (p q) (t : Fin n → Fin m)
    (v) (w : Fin n → M.Domain) (index : Kc_index_d J ω (v p) (v q))
    (names : ∀ i, Kh_name_d ω z (v p) (v q) (v (t i)) (w i)) :
    Rt_truth_d A B (kc_hc_compile_m φ p q t) v ↔ Kh_truth_d A (Kh_counted_d ω) φ w := by
  induction φ generalizing m with
  | falsum => rfl
  | equal i j =>
    obtain ⟨D,T,F,left⟩ := names i
    obtain ⟨E,Y,G,right⟩ := names j
    refine (kc_rt_rename_truth_l kc_eq_t _ A B v).trans ?_
    have eq : v ∘ (fun k => [p,q,t i,t j].get k) = fun k => [v p,v q,v (t i),v (t j)].get k :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)))))
    exact (Iff.of_eq (congrArg (Rt_truth_d A B kc_eq_t) eq)).trans
      (kc_eq_truth_l Z hw index hz zw (fun r => (Breal r).mpr) left right)
  | member i j =>
    obtain ⟨D,T,F,left⟩ := names i
    obtain ⟨E,Y,G,right⟩ := names j
    refine (kc_rt_rename_truth_l kc_mem_t _ A B v).trans ?_
    have eq : v ∘ (fun k => [p,q,t i,t j].get k) = fun k => [v p,v q,v (t i),v (t j)].get k :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)))))
    exact (Iff.of_eq (congrArg (Rt_truth_d A B kc_mem_t) eq)).trans
      (kc_mem_truth_l Z hw index hz zw (fun r => (Breal r).mpr) left right)
  | holds i =>
    obtain ⟨D,T,F,cert⟩ := names i
    refine (kc_rt_rename_truth_l kc_pred_t _ A B v).trans ?_
    have eq : v ∘ (fun k => [p,q,t i].get k) = fun k => [v p,v q,v (t i)].get k :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))))
    exact (Iff.of_eq (congrArg (Rt_truth_d A B kc_pred_t) eq)).trans
      (kc_pred_truth_l Z hw index.fst hz zw Breal sub cert)
  | neg _ ih => exact not_congr (ih p q t v w index names)
  | conj _ _ ih jh => exact and_congr (ih p q t v w index names) (jh p q t v w index names)
  | @existsE n φ ih =>
    let τ : Fin (n+1) → Fin (m+1) := Fin.cases 0 fun i => (t i).succ
    have child (b x : M.Domain) (h : Kh_name_d ω z (v p) (v q) b x) :
        Rt_truth_d A B (kc_hc_compile_m φ p.succ q.succ τ) (Fin.cases b v) ↔
          Kh_truth_d A (Kh_counted_d ω) φ (Fin.cases x w) :=
        by
          let vb : Fin (m+1) → M.Domain := Fin.cases b v
          let wx : Fin (n+1) → M.Domain := Fin.cases x w
          have idx : Kc_index_d J ω (vb p.succ) (vb q.succ) := index
          have all : ∀ i, Kh_name_d ω z (vb p.succ) (vb q.succ) (vb (τ i)) (wx i) := Fin.cases h names
          exact ih p.succ q.succ τ vb wx idx all
    change (∃ b, M.mem b B ∧
      Rt_truth_d A B (kc_rt_rename_m kc_valid_t (fun k => [p.succ,q.succ,0].get k)) (Fin.cases b v) ∧
      Rt_truth_d A B (kc_hc_compile_m φ p.succ q.succ τ) (Fin.cases b v)) ↔
        ∃ x, Kh_counted_d ω x ∧ Kh_truth_d A (Kh_counted_d ω) φ (Fin.cases x w)
    constructor
    · rintro ⟨b,bB,guard,truth⟩
      obtain ⟨x,hx,name⟩ := recover index bB ((kc_guard_truth_l v p q b).mp guard)
      exact ⟨x,hx,(child b x name).mp truth⟩
    · rintro ⟨x,⟨T,h,cover⟩,truth⟩
      obtain ⟨b,D,F,bf,cert⟩ := kc_object_encode_l Z hw zw index cover
      have valid := cert.valid_l Z (A := A) hw hz zw Breal index bf.1
      exact ⟨b,(Breal b).mpr bf.1,(kc_guard_truth_l v p q b).mpr valid,(child b x ⟨D,T,F,cert⟩).mpr truth⟩

#print axioms gh_hc_compile_by_actual_names
end UltimateL.Intro.RankMarker
