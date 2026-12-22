import UltimateL_WoodinGHChainSyntax

/-! Express the marking condition with a literal real, its canonical
name and an arbitrary column. The comparison row can use any chart. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhMarkGuard / ghMarkGuard_m (b a x w f g) in M :=
  ⟪Fn0_d(w,w,x) ∧ GhCodePair(w,f,g,x,f,a) ∧ Fn0_d(w,w,b)⟫

theorem ghMarkGuard_delta {n} (b a x w f g : Term n) :
    (ghMarkGuard_m b a x w f g).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj
    (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))))
    (fn0_delta_l ..))

noncomputable def ghEqHC {n} (a b : Kh_form_m n) : Kh_form_m n :=
  .conj (.neg (.conj a (.neg b))) (.neg (.conj b (.neg a)))

theorem gh_eq_hc_truth {n} {E : M.Domain} {HC : M.Domain → Prop} (a b : Kh_form_m n)
    (v : Fin n → M.Domain) :
    Kh_truth_d E HC (ghEqHC a b) v ↔ (Kh_truth_d E HC a v ↔ Kh_truth_d E HC b v) := by
  simp only [ghEqHC,Kh_truth_d]
  exact ⟨fun h => ⟨fun i => Classical.byContradiction fun j => h.1 ⟨i,j⟩,
    fun j => Classical.byContradiction fun i => h.2 ⟨j,i⟩⟩,
    fun h => ⟨fun p => p.2 (h.mp p.1),fun p => p.2 (h.mpr p.1)⟩⟩

noncomputable def ghMarkColumnHC : Kh_form_m 6 :=
  .existsE (.conj (kh_rename_m ghRealRowHC (fun i => [4,5,6,0,3].get i))
    (kh_rename_m hc_name_edge (fun i => [0,1,4,5,6].get i)))

noncomputable def ghMarkHC : Kh_form_m 3 :=
  .neg (.existsE (.existsE (.existsE (.conj
    (Kh_form_m.of_formula_l (ghMarkGuard_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))
      (ghMarkGuard_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl))
    (.neg (ghEqHC (kh_rename_m hc_name_edge (fun i => [1,0,3,4,5].get i)) ghMarkColumnHC))))))

variable (p : GhNameQueryData Z)
    (ct : p.HC = Kh_counted_d p.ω) (idx : Kc_index_d J p.ω p.f p.g)
include ct idx

private def ghMarkArgs (b a x : M.Domain) : Fin 6 → M.Domain :=
  Fin.cases b (Fin.cases a (Fin.cases x (fun i => [p.ω,p.f,p.g].get i)))

theorem gh_mark_column_hc_truth (a : M.Domain) {b x : M.Domain}
    (br : M.mem b p.R) (xh : p.HC x) :
    Kh_truth_d p.E p.HC ghMarkColumnHC (ghMarkArgs Z p b a x) ↔
      GhColumnQuery Z p.ω p.R p.P b x := by
  let v := ghMarkArgs Z p b a x
  have row (u) (uh : p.HC u) :
      Kh_truth_d p.E p.HC (kh_rename_m ghRealRowHC (fun i => [4,5,6,0,3].get i)) (Fin.cases u v) ↔
        GhRealRow Z p.ω p.R p.P u x := by
    have eq : (Fin.cases u v) ∘ (fun i : Fin 5 => [4,5,6,0,3].get i) =
        fun i => [p.ω,p.f,p.g,u,x].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    rw [kh_rename_truth_l,eq]
    exact gh_real_row_hc_truth Z p ct idx uh xh
  have edge (u) (ur : M.mem u p.R) :
      Kh_truth_d p.E p.HC (kh_rename_m hc_name_edge (fun i => [0,1,4,5,6].get i)) (Fin.cases u v) ↔
        Rd_entry_d u b p.P := by
    have eq : (Fin.cases u v) ∘ (fun i : Fin 5 => [0,1,4,5,6].get i) =
        fun i => [u,b,p.ω,p.f,p.g].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    rw [kh_rename_truth_l,eq]
    exact hc_name_edge_truth Z p.trans p.real p.cover p.wH p.fH p.gH p.read _ _ ur br
  constructor
  · rintro ⟨u,uh,hit,rel⟩
    obtain ⟨T,h,C,i,tr,sm,m,ix,iu⟩ := (row u uh).mp hit
    exact ⟨T,h,C,i,u,tr,sm,m,ix,iu,(edge u (m.names.output_mem_of_pairMember iu)).mp rel⟩
  · rintro ⟨T,h,C,i,u,tr,sm,m,ix,iu,rel⟩
    have ur := m.names.output_mem_of_pairMember iu
    have uh := p.cover _ ur
    exact ⟨u,uh,(row u uh).mpr ⟨T,h,C,i,tr,sm,m,ix,iu⟩,(edge u ur).mpr rel⟩

set_option maxHeartbeats 750000 in
theorem gh_mark_hc_truth :
    Kh_truth_d p.E p.HC ghMarkHC (fun i => [p.ω,p.f,p.g].get i) ↔
      GhMarked Z p.ω p.R p.f p.g p.P := by
  let ψ : Formula 1 6 := ghMarkGuard_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have cl : ψ.FreeClosed := ghMarkGuard_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  have guard (b a x) (bh : p.HC b) (ah : p.HC a) (xh : p.HC x) :
      Kh_truth_d p.E p.HC (Kh_form_m.of_formula_l ψ cl) (ghMarkArgs Z p b a x) ↔
        GhMarkGuard b a x p.ω p.f p.g := by
    have own : ∀ i, p.HC (ghMarkArgs Z p b a x i) :=
      Fin.cases bh (Fin.cases ah (Fin.cases xh (Fin.cases p.wH (Fin.cases p.fH (Fin.cases p.gH (fun i => i.elim0))))))
    exact (kh_delta0_truth_l Z.1 p.E p.trans ψ cl (ghMarkGuard_delta ..) _ own p.wH).trans
      (ghMarkGuard_sat_l Z.1 ⟨ghMarkArgs Z p b a x,fun _ => p.ω⟩ (.bound 0) (.bound 1)
        (.bound 2) (.bound 3) (.bound 4) (.bound 5))
  have body (b a x) (br : M.mem b p.R) (ar : M.mem a p.R) (xh : p.HC x) :
      Kh_truth_d p.E p.HC (ghEqHC (kh_rename_m hc_name_edge (fun i => [1,0,3,4,5].get i))
        ghMarkColumnHC) (ghMarkArgs Z p b a x) ↔
        (Rd_entry_d a b p.P ↔ GhColumnQuery Z p.ω p.R p.P b x) := by
    have eq : (ghMarkArgs Z p b a x) ∘ (fun i : Fin 5 => [1,0,3,4,5].get i) =
        fun i => [a,b,p.ω,p.f,p.g].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    rw [gh_eq_hc_truth,kh_rename_truth_l,eq]
    exact iff_congr (hc_name_edge_truth Z p.trans p.real p.cover p.wH p.fH p.gH p.read _ _ ar br)
      (gh_mark_column_hc_truth Z p ct idx a br xh)
  constructor
  · intro h x a b xr pair br
    have ar := (p.real.2 a).mpr (fn0_function_l (ZF.modelsKP Z) pair.1)
    have xh := p.cover _ xr
    have ah := p.cover _ ar
    have bh := p.cover _ br
    apply (body b a x br ar xh).mp
    apply Classical.byContradiction
    exact fun bad => h ⟨x,xh,a,ah,b,bh,(guard b a x bh ah xh).mpr
      ⟨fn0_of_function_l (ZF.modelsKP Z) ((p.real.2 x).mp xr),pair,
        fn0_of_function_l (ZF.modelsKP Z) ((p.real.2 b).mp br)⟩,bad⟩
  · intro h
    rintro ⟨x,xh,a,ah,b,bh,hit,miss⟩
    obtain ⟨fx,pair,fb⟩ := (guard b a x bh ah xh).mp hit
    have xr := (p.real.2 x).mpr (fn0_function_l (ZF.modelsKP Z) fx)
    have ar := (p.real.2 a).mpr (fn0_function_l (ZF.modelsKP Z) pair.1)
    have br := (p.real.2 b).mpr (fn0_function_l (ZF.modelsKP Z) fb)
    exact miss ((body b a x br ar xh).mpr (h x a b xr pair br))

attribute [irreducible] ghMarkHC
#print axioms gh_mark_column_hc_truth
#print axioms gh_mark_hc_truth
end UltimateL.Intro.RankMarker
