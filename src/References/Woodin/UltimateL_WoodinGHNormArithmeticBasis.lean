import UltimateL_WoodinGHNormPullbackChart
import UltimateL_WoodinGHNormNamedRealSet
import UltimateL_WoodinGHNormIntrinsicChartTest
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax

/-! A *recognized*, not postulated, arithmetic helper. The named
domain of the literal f recovers the actual omega, and the checked
real carrier is the full Baire space. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The first slot is the literal f. The remaining seven slots are
the values w,R,F,U,V,E,d of a proposed arithmetic basis. -/
noncomputable def ghNormLiteralBasis_m : Formula 1 8 :=
  .conj (fn0_m (.bound 1) (.bound 1) (.bound 0))
    (.conj (gs_space_m (.bound 1) (.bound 2) (.bound 3))
      (.conj (sh_product_m (.bound 4) (.bound 3) (.bound 3))
        (.conj (sh_product_m (.bound 5) (.bound 3) (.bound 4))
          (.conj (gs_index_m (.bound 1) (.bound 5) (.bound 6))
            (.mem (.bound 7) (.bound 1))))))

theorem gh_norm_arithmetic_basis_delta : ghNormLiteralBasis_m.IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (gs_space_delta_l ..)
    (.conj (sh_product_delta_l ..) (.conj (sh_product_delta_l ..)
      (.conj (gs_index_delta_l ..) (.mem _ _)))))

theorem gh_norm_arithmetic_basis_closed : ghNormLiteralBasis_m.FreeClosed := by
  unfold ghNormLiteralBasis_m
  exact ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,
    gs_space_m_freeClosed _ _ _ rfl rfl rfl,
    sh_product_m_freeClosed _ _ _ rfl rfl rfl,
    sh_product_m_freeClosed _ _ _ rfl rfl rfl,
    gs_index_m_freeClosed _ _ _ rfl rfl rfl,⟨rfl,rfl⟩⟩

theorem gh_norm_arithmetic_basis_semantics {w R f g R' : M.Domain} {b : Basis M}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (eq : R'=R) :
    Formula.satisfies (⟨Fin.cases f (ghNormArithmeticValues b R'),fun _=>f⟩ : Env M 8)
      ghNormLiteralBasis_m ↔ b.Valid Z R ∧ b.w=w := by
  subst R'
  let ρ : Env M 8 := ⟨Fin.cases f (ghNormArithmeticValues b R),fun _=>f⟩
  have rd : Formula.satisfies ρ ghNormLiteralBasis_m ↔
      Fn0_d b.w b.w f ∧ Gs_space_d b.w R b.T ∧
      M.IsCartesianProduct J b.U b.T b.T ∧
      M.IsCartesianProduct J b.V b.T b.U ∧ Gs_index_d b.w b.V b.E ∧ M.mem b.d b.w := by
    simp only [ghNormLiteralBasis_m, Formula.satisfies_conj_iff, fn0_sat_l Z.1,
      gs_space_sat_l Z.1, sh_product_sat_l K, gs_index_sat_l Z.1, Formula.satisfies_mem_iff]
    rfl
  refine rd.trans ⟨?_,?_⟩
  · rintro ⟨fF,fin,two,three,inj,digit⟩
    have eq : b.w = w := Z.1.eq_of_same_members _ _ fun n =>
      ⟨fun hn => by
        obtain ⟨i,_,r⟩ := fF.2.1 n hn
        exact (idx.fst.bound_l r).1,
       fun hn => by
        obtain ⟨i,_,r⟩ := idx.fst.2.1 n hn
        exact (fF.bound_l r).1⟩
    let r' : Baire_d J b.w R := eq.symm ▸ real
    exact ⟨⟨r',(gs_space_iff_l Z r').mp fin,two,three,(gs_index_iff_l K).mp inj,digit⟩,eq⟩
  · rintro ⟨good,eq⟩
    exact ⟨eq.symm ▸ idx.fst,(gs_space_iff_l Z good.reals).mpr good.finite,
      good.two,good.three,(gs_index_iff_l K).mpr good.index,good.digit⟩

/-- Every genuine parsed real chart supports bounded formula
evaluation, not just the particular charts from our constructor. -/
theorem gh_norm_certificate_of_base {w R f g T A G : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (base : GhNormChartBase (M:=M) w R f g T A G) :
    GhNormCertificateDiagram Z w R f g T A G := by
  obtain ⟨sub,trans,P,wc,read,ep,anchor⟩ := base
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  let hne : ∃ x, M.mem x R := ⟨f,fr⟩
  obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.fst
  let tn : Nonempty {x // M.mem x T} := ⟨⟨f,(wc.function.bound_l (anchor _ fr _ pa)).2⟩⟩
  obtain ⟨j,jedge,_,jt⟩ := collapse_formula Z hne wc (gh_forward_congr Z wc ep) tn
  refine ⟨sub,wc.onto,(fun x a xr p => anchor x xr a p),?_⟩
  intro n m φ cl bounded p q t v ρ hf hg vr vg
  let L := smdl_structure_l J (R:=P) hne
  let η : Env L n := ⟨fun i => ⟨v (t i),vr i⟩,fun _=>⟨f,fr⟩⟩
  have e₁ := gh_real_raw_truth Z real idx sub read hne φ cl p q t v hf hg η (fun _ => rfl)
  have e₂ := jt φ η
  have e₃ := rt_model_delta_l trans tn bounded (image_env_l j η)
  refine e₁.trans (e₂.trans (e₃.trans (Formula.closed_env_l φ cl ?_)))
  funext i
  exact (fn0_function_l K wc.function).1.2 (v (t i)) _ _ (jedge (η.bound i)) (vg i)

/-- The proposed names are bounded reals. This formula verifies all
of them in a genuinely well-founded chart, using no set parameter
besides the arithmetic data lane. -/
noncomputable def ghNormArithmeticNames_t {m} (p q : Fin m) (u : Fin 7 → Fin m) :
    Rt_form_m m :=
  .conj (kc_rt_rename_m ghNormRawChartTest (fun i=>[p,q].get i))
    (.conj (kc_rt_rename_m ghNormFullRealCarrier (fun i=>[u 1,p,q].get i))
      (.existsR (.conj (ghNormPairAt p.succ p.succ p.succ q.succ 0)
        (gh_real_raw_t ghNormLiteralBasis_m gh_norm_arithmetic_basis_closed
          p.succ q.succ (Fin.cases 0 (Fin.succ ∘ u))))))

private theorem gh_norm_arithmetic_names_fields {w R f g T A G : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (base : GhNormChartBase (M:=M) w R f g T A G)
    {m} (p q : Fin m) (u : Fin 7 → Fin m) (v : Fin m → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i, M.mem (v i) R)
    {b : Basis M} {R' : M.Domain}
    (names : ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R' i) G) :
    Rt_truth_d A R
      (.conj (kc_rt_rename_m ghNormFullRealCarrier (fun i=>[u 1,p,q].get i))
        (.existsR (.conj (ghNormPairAt p.succ p.succ p.succ q.succ 0)
          (gh_real_raw_t ghNormLiteralBasis_m gh_norm_arithmetic_basis_closed
            p.succ q.succ (Fin.cases 0 (Fin.succ ∘ u)))))) v ↔
      R'=R ∧ b.Valid Z R ∧ b.w=w := by
  have e₀ : v ∘ (fun i : Fin 3 => [u 1,p,q].get i) = fun i=>[v (u 1),f,g].get i :=
    funext (Fin.cases rfl (Fin.cases vf (Fin.cases vg (fun i=>i.elim0))))
  have fr : M.mem f R := vf ▸ vr p
  have cr := (kc_rt_rename_truth_l ghNormFullRealCarrier (fun i=>[u 1,p,q].get i) A R v).trans
    ((Iff.of_eq (congrArg (Rt_truth_d A R ghNormFullRealCarrier) e₀)).trans
      (gh_norm_full_real_carrier Z real dc idx base (vr (u 1)) (names 1)))
  have diagram := gh_norm_certificate_of_base Z real idx base
  have body (e : R'=R) (a : M.Domain) (ar : M.mem a R) :
      let s : Fin (m+1) → M.Domain := Fin.cases a v
      Rt_truth_d A R (.conj (ghNormPairAt p.succ p.succ p.succ q.succ 0)
        (gh_real_raw_t ghNormLiteralBasis_m gh_norm_arithmetic_basis_closed p.succ q.succ
          (Fin.cases 0 (Fin.succ ∘ u)))) s ↔
      GhCodePair w f g f f a ∧ b.Valid Z R ∧ b.w=w := by
    let s : Fin (m+1) → M.Domain := Fin.cases a v
    let at' : Fin 8 → Fin (m+1) := Fin.cases 0 (Fin.succ ∘ u)
    have sf : s p.succ = f := vf
    have sg : s q.succ = g := vg
    have si : Kc_index_d J w (s p.succ) (s q.succ) := sf.symm ▸ sg.symm ▸ idx
    have sa : s 0 = a := rfl
    have sr : ∀ i, M.mem (s i) R := Fin.cases ar vr
    have pair : Rt_truth_d A R (ghNormPairAt p.succ p.succ p.succ q.succ 0) s ↔
        GhCodePair w f g f f a := by
      simpa only [sf,sg,sa] using gh_norm_pair_at_truth (O:=A) Z real s p.succ p.succ p.succ q.succ 0 si sr
    let ρ : Env M 8 := ⟨Fin.cases f (ghNormArithmeticValues b R'),fun _=>f⟩
    have is (pa : GhCodePair w f g f f a) :
        Rt_truth_d A R (gh_real_raw_t ghNormLiteralBasis_m gh_norm_arithmetic_basis_closed
          p.succ q.succ at') s ↔ b.Valid Z R ∧ b.w=w :=
      (diagram.evaluates ghNormLiteralBasis_m gh_norm_arithmetic_basis_closed gh_norm_arithmetic_basis_delta
        p.succ q.succ at' s ρ sf sg (fun i => sr (at' i))
        (Fin.cases (diagram.anchors f a fr pa) names)).trans (gh_norm_arithmetic_basis_semantics Z real idx e)
    exact ⟨fun ⟨yes,rest⟩ => ⟨pair.mp yes,(is (pair.mp yes)).mp rest⟩,
      fun ⟨pa,rest⟩ => ⟨pair.mpr pa,(is pa).mpr rest⟩⟩
  constructor
  · rintro ⟨full,a,ar,ha⟩
    have eq : R'=R := cr.mp full
    exact ⟨eq,((body eq a ar).mp ha).2⟩
  · rintro ⟨eq,basis,bw⟩
    obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.fst
    have ar := (real.2 a).mpr (fn0_function_l K pa.1)
    exact ⟨cr.mpr eq,a,ar,(body eq a ar).mpr ⟨pa,basis,bw⟩⟩

/-- All arithmetic names, the natural domain, the real carrier and
basis are reconstructed from a successful finite real-syntax test. -/
theorem gh_norm_arithmetic_names_exact {w R f g A : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (sub : M.MemberSubset A R)
    {m} (p q : Fin m) (u : Fin 7 → Fin m) (v : Fin m → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i, M.mem (v i) R) :
    Rt_truth_d A R (ghNormArithmeticNames_t p q u) v ↔
      ∃ b T G, GhNormChartBase (M:=M) w R f g T A G ∧ b.Valid Z R ∧ b.w=w ∧
        ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G := by
  have ea : v ∘ (fun i : Fin 2 => [p,q].get i) = fun i=>[f,g].get i :=
    funext (Fin.cases vf (Fin.cases vg (fun i=>i.elim0)))
  have ch := (kc_rt_rename_truth_l ghNormRawChartTest (fun i=>[p,q].get i) A R v).trans
    ((Iff.of_eq (congrArg (Rt_truth_d A R ghNormRawChartTest) ea)).trans
      (gh_norm_raw_chart_test_exact Z real dc idx sub))
  constructor
  · rintro ⟨chart,fields⟩
    obtain ⟨T,G,base⟩ := ch.mp chart
    have copy := base
    obtain ⟨_,_,Q,wc,_,_,_⟩ := copy
    let y : Fin 7 → M.Domain := fun i => Classical.choose (wc.function.2.1 (v (u i)) (vr (u i)))
    have rd i : Rd_entry_d (v (u i)) (y i) G :=
      (Classical.choose_spec (wc.function.2.1 (v (u i)) (vr (u i)))).2
    let b : Basis M := ⟨y 0,y 2,y 3,y 4,y 5,y 6⟩
    have ey : ghNormArithmeticValues b (y 1) = y :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))))
    have rr (i : Fin 7) : Rd_entry_d (v (u i)) (ghNormArithmeticValues b (y 1) i) G := by
      rw [ey]
      exact rd i
    obtain ⟨eq,basis,bw⟩ := (gh_norm_arithmetic_names_fields Z real dc idx base p q u v vf vg vr rr).mp fields
    exact ⟨b,T,G,base,basis,bw,fun i => by simpa only [eq] using rr i⟩
  · rintro ⟨b,T,G,base,basis,bw,names⟩
    exact ⟨ch.mpr ⟨T,G,base⟩,
      (gh_norm_arithmetic_names_fields Z real dc idx base p q u v vf vg vr names).mpr ⟨rfl,basis,bw⟩⟩

/-- There is a genuine helper with checked names; the recognition
endpoint is not vacuous. -/
theorem gh_norm_arithmetic_named_helper_exists {w R f g : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) :
    ∃ b T A G, ∃ n : Fin 7 → M.Domain,
      GhNormChartBase (M:=M) w R f g T A G ∧ b.Valid Z R ∧ b.w=w ∧
        (∀ i, M.mem (n i) R) ∧ ∀ i, Rd_entry_d (n i) (ghNormArithmeticValues b R i) G := by
  obtain ⟨b,T,Q,basis,bw,tr,rsub,QF,QO,all⟩ := gh_norm_arithmetic_carrier_exists Z real
  obtain ⟨G,gf,go,marked⟩ := gh_marked_surjection Z real idx rsub QF QO
  obtain ⟨A,P,sub,_,read,edge,wf⟩ := gh_forward_code Z real idx tr gf go
  let n : Fin 7 → M.Domain := fun i => Classical.choose (go _ (all i))
  have rd i := Classical.choose_spec (go _ (all i))
  exact ⟨b,T,A,G,n,⟨sub,tr,P,wf,read,edge,fun r rr a => marked r a rr⟩,
    basis,bw,fun i=>(rd i).1,fun i=>(rd i).2⟩

set_option maxHeartbeats 1200000 in
theorem gh_norm_arithmetic_checked_exists {w R f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g) :
    ∃ A, ∃ n : Fin 7 → M.Domain, M.MemberSubset A R ∧ (∀i, M.mem (n i) R) ∧
      Rt_truth_d A R (ghNormArithmeticNames_t 0 1 (fun i=>i.succ.succ))
        (Fin.cases f (Fin.cases g n)) := by
  obtain ⟨b,T,A,G,n,base,basis,bw,nr,rd⟩ := gh_norm_arithmetic_named_helper_exists Z real idx
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have sub : M.MemberSubset A R := base.1
  let v : Fin 9 → M.Domain := Fin.cases f (Fin.cases g n)
  let u : Fin 7 → Fin 9 := fun i=>i.succ.succ
  have vr : ∀ i, M.mem (v i) R := Fin.cases fr (Fin.cases gr nr)
  have names : ∀i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G := rd
  exact ⟨A,n,sub,nr,(gh_norm_arithmetic_names_exact Z real dc idx sub 0 1 u v rfl rfl vr).mpr
    ⟨b,T,G,base,basis,bw,names⟩⟩

#print axioms gh_norm_arithmetic_named_helper_exists
#print axioms gh_norm_arithmetic_checked_exists
#print axioms gh_norm_arithmetic_names_exact
#print axioms gh_norm_arithmetic_basis_semantics
#print axioms gh_norm_certificate_of_base
end UltimateL.Intro.RankMarker
