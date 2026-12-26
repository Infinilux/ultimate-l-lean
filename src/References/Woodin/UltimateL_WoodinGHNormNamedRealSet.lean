import UltimateL_WoodinGHNormFlatFamilySeed
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

noncomputable def ghNormIff {n} (a b : Rt_form_m n) : Rt_form_m n :=
  .conj (.neg (.conj a (.neg b))) (.neg (.conj b (.neg a)))

theorem gh_norm_iff {n} (a b : Rt_form_m n) (H R : M.Domain) (v : Fin n → M.Domain) :
    Rt_truth_d H R (ghNormIff a b) v ↔ (Rt_truth_d H R a v ↔ Rt_truth_d H R b v) :=
  ⟨fun h => ⟨fun ha=>Classical.byContradiction (fun hb=>h.1 ⟨ha,hb⟩),
    fun hb=>Classical.byContradiction (fun ha=>h.2 ⟨hb,ha⟩)⟩,
    fun h => ⟨fun n=>n.2 (h.mp n.1),fun n=>n.2 (h.mpr n.1)⟩⟩

/-- r,n,f,g: r is a literal real while n is the name of an arbitrary
object. Do not accidentally test raw membership of r as a name. -/
noncomputable def ghNormLiteralMember : Rt_form_m 4 :=
  .existsR (.conj (kc_rt_rename_m ghTablePair (fun i=>[1,3,3,4,0].get i))
    (kc_rt_rename_m gh_real_edge_t (fun i=>[0,2,3,4].get i)))

theorem gh_norm_literal_member {w R f g T L G n N r : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (base : GhNormChartBase (M:=M) w R f g T L G) (nr : M.mem n R) (nN : Rd_entry_d n N G)
    (rr : M.mem r R) :
    Rt_truth_d L R ghNormLiteralMember (fun i => [r,n,f,g].get i) ↔ M.mem r N := by
  obtain ⟨lr,_,Q,_,rd,edge,mark⟩ := base
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  let v : Fin 4 → M.Domain := fun i=>[r,n,f,g].get i
  have p a (ar : M.mem a R) : Rt_truth_d L R
      (kc_rt_rename_m ghTablePair (fun i=>[1,3,3,4,0].get i)) (Fin.cases a v) ↔ GhCodePair w f g r f a := by
    rw [kc_rt_rename_truth_l]
    have eq : (Fin.cases a v : Fin 5 → M.Domain) ∘ (fun i : Fin 5 => ([1,3,3,4,0]:List (Fin 5)).get i)
        = fun i=>[r,f,f,g,a].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))))))
    rw [eq]
    exact gh_table_pair Z real idx rr fr ar
  have e a (ar : M.mem a R) : Rt_truth_d L R
      (kc_rt_rename_m gh_real_edge_t (fun i=>[0,2,3,4].get i)) (Fin.cases a v) ↔ Rd_entry_d a n Q := by
    rw [kc_rt_rename_truth_l]
    have eq : (Fin.cases a v : Fin 5 → M.Domain) ∘ (fun i : Fin 4 => ([0,2,3,4]:List (Fin 5)).get i)
        = fun i=>[a,n,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0)))))
    rw [eq]
    exact gh_real_edge_exact Z real idx lr rd ar nr
  constructor
  · rintro ⟨a,ar,pair,hit⟩
    exact (edge a n r N (mark r rr a ((p a ar).mp pair)) nN).mp ((e a ar).mp hit)
  · intro hit
    obtain ⟨a,pair⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K ((real.2 r).mp rr)) idx.fst
    have ar := (real.2 a).mpr (fn0_function_l K pair.1)
    exact ⟨a,ar,(p a ar).mpr pair,(e a ar).mpr ((edge _ _ _ _ (mark r rr a pair) nN).mpr hit)⟩

/-- n,f,g: n names the actual real space R, not a subset merely containing
the literal reals. Every arbitrary member must itself equal a literal real. -/
noncomputable def ghNormFullRealCarrier : Rt_form_m 3 :=
  .forallR (ghNormIff gh_real_edge_t
    (.existsR (kc_rt_rename_m gh_row_real_t (fun i=>[1,0,3,4].get i))))

theorem gh_norm_full_real_carrier {w R f g T L G n N : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (base : GhNormChartBase (M:=M) w R f g T L G) (nr : M.mem n R) (nN : Rd_entry_d n N G) :
    Rt_truth_d L R ghNormFullRealCarrier (fun i => [n,f,g].get i) ↔ N=R := by
  obtain ⟨lr,tr,Q,wc,rd,edge,mark⟩ := base
  let v : Fin 3 → M.Domain := fun i=>[n,f,g].get i
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have all : M.MemberSubset R T := by
    intro y yr
    obtain ⟨a,p⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K ((real.2 y).mp yr)) idx.fst
    exact (wc.function.bound_l (mark y yr a p)).2
  have atom a (ar : M.mem a R) : Rt_truth_d L R gh_real_edge_t (Fin.cases a v) ↔ Rd_entry_d a n Q := by
    have eq : (Fin.cases a v : Fin 4 → M.Domain) = fun i=>[a,n,f,g].get i :=
      funext (Fin.cases rfl (fun _=>rfl))
    rw [eq]
    exact gh_real_edge_exact Z real idx lr rd ar nr
  have row a y (ar : M.mem a R) (yr : M.mem y R) :
      Rt_truth_d L R (kc_rt_rename_m gh_row_real_t (fun i=>[1,0,3,4].get i))
        (Fin.cases y (Fin.cases a v)) ↔ Rd_entry_d a y G := by
    rw [kc_rt_rename_truth_l]
    have eq : (Fin.cases y (Fin.cases a v) : Fin 5 → M.Domain) ∘ (fun i : Fin 4=>([1,0,3,4]:List (Fin 5)).get i)
        = fun i=>[a,y,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0)))))
    rw [eq]
    exact (gh_four_real_truth_dc Z real dc idx lr ar yr gh_row_hc_t).trans
      ((gh_row_hc_truth Z real idx ar yr rd).trans
        (gh_real_row_iff_value Z real (gh_choice_of_dc Z real.1 ⟨f,fr⟩ dc) all wc edge yr))
  have read : Rt_truth_d L R ghNormFullRealCarrier v ↔
      ∀ a, M.mem a R → (Rd_entry_d a n Q ↔ ∃ y, M.mem y R ∧ Rd_entry_d a y G) := by
    apply forall_congr'
    intro a
    apply forall_congr'
    intro ar
    exact (gh_norm_iff _ _ _ _ _).trans (iff_congr (atom a ar)
      (exists_congr fun y=>and_congr_right fun yr=>row a y ar yr))
  refine read.trans ⟨?_,?_⟩
  · intro h
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro yn
      obtain ⟨a,ar,ay⟩ := wc.onto y (tr N (wc.function.bound_l nN).2 y yn)
      obtain ⟨z,zr,az⟩ := (h a ar).mp ((edge _ _ _ _ ay nN).mpr yn)
      exact (fn0_function_l K wc.function).1.2 _ _ _ ay az ▸ zr
    · intro yr
      obtain ⟨a,ar,ay⟩ := wc.onto y (all _ yr)
      exact (edge _ _ _ _ ay nN).mp ((h a ar).mpr ⟨y,yr,ay⟩)
  · rintro rfl a ar
    obtain ⟨y,_,ay⟩ := wc.function.2.1 a ar
    exact (edge _ _ _ _ ay nN).trans ⟨fun yr=>⟨y,yr,ay⟩,
      fun ⟨z,zr,az⟩=>(fn0_function_l K wc.function).1.2 _ _ _ ay az ▸ zr⟩

#print axioms gh_norm_full_real_carrier
end UltimateL.Intro.RankMarker