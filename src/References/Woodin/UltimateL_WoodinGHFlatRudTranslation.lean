import UltimateL_WoodinGHFlatTermCoverage
/-! Computing a single rudimentary term in any one native containing chart.
The ternary operation is tested via its actual bounded graph, not merely
by a one-sided inclusion of its members. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U : M.Domain}
include real ad dc th in
theorem gh_pc_cut_pair {a : M.Domain → M.Domain}
    (an : GhRealName (M:=M) w a) (body : M.Domain → M.Domain → M.Domain → Prop)
    (pc : ∀ {u v t}, GhRealName (M:=M) w u → GhRealName (M:=M) w v → GhRealName (M:=M) w t →
      GhPointclass Z w R θ (fun x => body (u x) (v x) (t x))) :
    GhPointclass Z w R θ (fun x => ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧
      GhCodePair w f g p q (a x) ∧ body x p q) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  refine gh_pc_ex Z real ad dc th co (body:=fun x p => ∃ q, M.mem q R ∧
    GhCodePair w f g p q (a x) ∧ body x p q) ?_
  refine gh_pc_ex Z real ad dc th co (body:=fun x q => GhCodePair w f g (r x) q (a (l x)) ∧
    body (l x) (r x) q) ?_
  have ll := gh_real_comp Z real co.1 co.1
  have rl := gh_real_comp Z real co.2.1 co.1
  exact gh_pc_and Z real ad dc th (gh_pc_name_pair Z real ad dc th
    (gh_pc_unconditional_top Z real ad dc th) rl co.2.1 (gh_real_comp Z real an ll) f g)
    (pc ll rl co.2.1)

def GhFlatEval (D H : M.Domain) (k : Rd_sym) (a b c q : M.Domain) : Prop :=
  ∃ u v r x, Rd_entry_d a u D ∧ Rd_entry_d b v D ∧ Rd_entry_d c r D ∧ Rd_fun_d k u v r x ∧ Rd_entry_d q x H

include real ad dc th in
set_option maxHeartbeats 2200000 in
theorem gh_flat_eval_pc (chart : GhNativeAt Z w R θ f g U H)
    (sub : ∀ p x, Rd_entry_d p x D → M.mem x U)
    (pc : GhBinaryTest Z w R θ (GhChartMatch (M:=M) D H))
    (k : Rd_sym) {a b c q : M.Domain → M.Domain}
    (an : GhRealName (M:=M) w a) (bn : GhRealName (M:=M) w b)
    (cn : GhRealName (M:=M) w c) (qn : GhRealName (M:=M) w q) :
    GhPointclass Z w R θ (fun x => GhFlatEval (M:=M) D H k (a x) (b x) (c x) (q x)) := by
  classical
  obtain ⟨E,P,pres,wc,rd,edge,_⟩ := gh_nativeAt_parts Z chart
  have ep : GhBinaryTest Z w R θ (fun p q => Rd_entry_d p q P) :=
    @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  let decode a := if ar : M.mem a R then (wc.function.2.1 a ar).choose else U
  have read a (ar : M.mem a R) : Rd_entry_d a (decode a) H := by
    simpa [ar,decode] using (wc.function.2.1 a ar).choose_spec.2
  have act {v : M.Domain → Fin 4 → M.Domain} (nv : GhVariables (M:=M) w v) :
      GhPointclass Z w R θ (fun x =>
        Rd_fun_d k (decode (v x 0)) (decode (v x 1)) (decode (v x 2)) (decode (v x 3))) := by
    let ρ : M.Domain → Env M 4 := fun x => ⟨decode ∘ v x,fun _ => U⟩
    have p := gh_exact_diagram_delta Z real ad dc th wc edge @ep decode read
      (rd_graph_delta_l k (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3))
      (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl) v nv ρ (fun _ _ _ => rfl)
    exact gh_pc_congr Z p (fun x _ => rd_graph_sat_l K (ρ x) k _ _ _ _)
  let test x u v r := GhChartMatch (M:=M) D H (a x) u ∧ GhChartMatch (M:=M) D H (b x) v ∧
    GhChartMatch (M:=M) D H (c x) r ∧ Rd_fun_d k (decode u) (decode v) (decode r) (decode (q x))
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have full : GhPointclass Z w R θ (fun x => ∃ u, M.mem u R ∧ ∃ v, M.mem v R ∧ ∃ h, M.mem h R ∧ test x u v h) := by
    refine gh_pc_ex Z real ad dc th co (body:=fun x u => ∃ v, M.mem v R ∧ ∃ h, M.mem h R ∧ test x u v h) ?_
    refine gh_pc_ex Z real ad dc th co (body:=fun x v => ∃ h, M.mem h R ∧ test (l x) (r x) v h) ?_
    refine gh_pc_ex Z real ad dc th co (body:=fun x h => test (l (l x)) (r (l x)) (r x) h) ?_
    have ll := gh_real_comp Z real co.1 co.1
    have lll := gh_real_comp Z real co.1 ll
    have rll := gh_real_comp Z real co.2.1 ll
    have rl := gh_real_comp Z real co.2.1 co.1
    exact gh_pc_and Z real ad dc th (pc (gh_real_comp Z real an lll) rll)
      (gh_pc_and Z real ad dc th (pc (gh_real_comp Z real bn lll) rl)
        (gh_pc_and Z real ad dc th (pc (gh_real_comp Z real cn lll) co.2.1)
          (act (gh_four_names rll rl co.2.1 (gh_real_comp Z real qn lll)))))
  have eq p (pr : M.mem p R) y (py : Rd_entry_d p y H) : decode p=y :=
    (fn0_function_l K wc.function).1.2 p _ _ (read _ pr) py
  apply gh_pc_congr Z full
  intro x xf
  have qr := (real.2 _).mpr (fn0_function_l K (qn.2.2 _ xf))
  constructor
  · rintro ⟨i,ir,j,jr,h,hr,⟨u,au,iu⟩,⟨v,bv,jv⟩,⟨t,ct,ht⟩,op⟩
    rw [eq _ ir _ iu,eq _ jr _ jv,eq _ hr _ ht] at op
    exact ⟨u,v,t,_,au,bv,ct,op,read _ qr⟩
  · rintro ⟨u,v,t,y,au,bv,ct,op,qy⟩
    obtain ⟨i,ir,iu⟩ := wc.onto _ (sub _ _ au)
    obtain ⟨j,jr,jv⟩ := wc.onto _ (sub _ _ bv)
    obtain ⟨h,hr,ht⟩ := wc.onto _ (sub _ _ ct)
    refine ⟨i,ir,j,jr,h,hr,⟨u,au,iu⟩,⟨v,bv,jv⟩,⟨t,ct,ht⟩,?_⟩
    rw [eq _ ir _ iu,eq _ jr _ jv,eq _ hr _ ht,eq _ qr _ qy]
    exact op

include real ad dc th in
set_option maxHeartbeats 1500000 in
theorem gh_flat_apply_pc (chart : GhNativeAt Z w R θ f g U H)
    (sub : ∀ p x, Rd_entry_d p x D → M.mem x U)
    (pc : GhBinaryTest Z w R θ (GhChartMatch (M:=M) D H)) (k : Rd_sym) :
    GhBinaryTest Z w R θ (fun p q => ∃ y, GhFlatApply (M:=M) k w R f g D p y ∧ Rd_entry_d q y H) := by
  intro p q pn qn
  let body x a s := ∃ b, M.mem b R ∧ ∃ c, M.mem c R ∧ GhCodePair w f g b c s ∧
      GhFlatEval (M:=M) D H k a b c (q x)
  have inner {u v t} (un : GhRealName (M:=M) w u) (vn : GhRealName (M:=M) w v)
      (tn : GhRealName (M:=M) w t) : GhPointclass Z w R θ (fun x => body (u x) (v x) (t x)) := by
    apply gh_pc_cut_pair Z real ad dc th tn (fun x b c => GhFlatEval (M:=M) D H k (v x) b c (q (u x)))
    intro h b c hn bn cn
    exact gh_flat_eval_pc Z real ad dc th chart sub @pc k (gh_real_comp Z real vn hn) bn cn
      (gh_real_comp Z real qn (gh_real_comp Z real un hn))
  apply gh_pc_congr Z (gh_pc_cut_pair (f:=f) (g:=g) Z real ad dc th pn body @inner)
  intro x _
  constructor
  · rintro ⟨a,ar,s,sr,as',b,br,c,cr,bc,u,v,t,y,au,bv,ct,op,qy⟩
    exact ⟨y,⟨a,ar,s,sr,b,br,c,cr,as',bc,u,v,t,au,bv,ct,op⟩,qy⟩
  · rintro ⟨y,⟨a,ar,s,sr,b,br,c,cr,as',bc,u,v,t,au,bv,ct,op⟩,qy⟩
    exact ⟨a,ar,s,sr,as',b,br,c,cr,bc,u,v,t,y,au,bv,ct,op,qy⟩

#print axioms gh_flat_eval_pc
#print axioms gh_flat_apply_pc
end UltimateL.Intro.RankMarker
