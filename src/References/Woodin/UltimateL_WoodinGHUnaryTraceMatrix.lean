import UltimateL_WoodinGHGapConstructibleCut
import UltimateL_WoodinGHTraceDualScale

/-! Eliminate the two coordinate reals, intrinsically in the real language.
They are the inverse of the canonical ordinal-square collapse, not an
arbitrary pairing of omega with its square. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLex6 / ghLex6_m (a b c d m n) in M using Z.1 :=
  ⟪Formula.satisfies_isOrdinalMaximum_iff(a,b,m) ∧ Formula.satisfies_isOrdinalMaximum_iff(c,d,n) ∧
    (m ∈ n ∨ GhEqual(m,n) ∧ (a ∈ c ∨ GhEqual(a,c) ∧ b ∈ d))⟫

private theorem lex6_delta {k} (a b c d m n : Term k) : (ghLex6_m a b c d m n).IsDelta0 := by
  have mm (x y z : Term k) : (Formula.isOrdinalMaximum x y z).IsDelta0 :=
    .disj (.conj (.atom _ _ _) (.disj (.atom _ _ _) (.mem _ _))) (.conj (.atom _ _ _) (.mem _ _))
  exact .conj (mm ..) (.conj (mm ..) (.disj (.mem _ _) (.conj (.atom _ _ _) (.disj (.mem _ _) (.conj (.atom _ _ _) (.mem _ _))))))

variable {w R f g : M.Domain}
def GhNumOrder (w a b c d : M.Domain) : Prop :=
  ∃ m, M.mem m w ∧ ∃ n, M.mem n w ∧ GhLex6 (M:=M) a b c d m n

def GhCoordinatesIntrinsic (w f g : M.Domain) : Prop :=
  (∀ i, M.mem i w → ∀ j, M.mem j w → ∃ k, M.mem k w ∧ Rd_entry_d k i f ∧ Rd_entry_d k j g) ∧
  ∀ k, M.mem k w → ∀ l, M.mem l w → ∀ a, M.mem a w → ∀ b, M.mem b w →
    ∀ c, M.mem c w → ∀ d, M.mem d w →
      Rd_entry_d k a f → Rd_entry_d k b g → Rd_entry_d l c f → Rd_entry_d l d g →
      (GhNumOrder (M:=M) w a b c d ↔ M.mem k l)

private theorem numOrder {a b c d p q : M.Domain}
    (aw : M.mem a w) (bw : M.mem b w) (cw : M.mem c w) (dw : M.mem d w)
    (pair : KPair_d M p a b) (pair' : KPair_d M q c d) :
    Oc_less_d w p q ↔ GhNumOrder (M:=M) w a b c d := by
  refine ⟨?_,?_⟩
  · rintro ⟨a',_,b',_,c',_,d',_,m,mw,n,nw,ab,cd,ok⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab pair
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cd pair'
    exact ⟨m,mw,n,nw,ok⟩
  rintro ⟨m,mw,n,nw,ok⟩
  exact ⟨a,aw,b,bw,c,cw,d,dw,m,mw,n,nw,pair,pair',ok⟩

theorem gh_coordinates_intrinsic_iff (hw : M.IsOmega w)
    (ff : Fn0_d w w f) (gg : Fn0_d w w g) :
    GhCoordinatesIntrinsic (M:=M) w f g ↔ Kc_index_d J w f g := by
  obtain ⟨P,Q,cart,sq⟩ := kc_natural_square_l Z hw
  have ow := hw.isOrdinal K
  constructor
  · rintro ⟨cover,ordered⟩
    obtainₛ (point) H,fn,read := ⟪p ∈ P ↦ k ∈ w | ∃ i ∈ w, ∃ j ∈ w, kpair0_sat_l(p,i,j) ∧
      rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g)⟫ using J
    case value =>
      intro p hp
      obtain ⟨i,iw,j,jw,ij⟩ := (cart p).mp hp
      obtain ⟨k,kw,ki,kj⟩ := cover i iw j jw
      refine ⟨k,kw,⟨i,iw,j,jw,ij,ki,kj⟩,?_⟩
      rintro l ⟨u,uw,v,vw,uv,lu,lv⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ij uv
      have lw := (ff.bound_l lu).1
      rcases KP.ordinal_trichotomy_l K (ow.mem kw) (ow.mem lw) with eq|kl|lk
      · exact eq
      · have lt := (ordered k kw l lw _ uw _ vw _ uw _ vw ki kj lu lv).mpr kl
        exact (KP.mem_irrefl_d K k ((ordered k kw k kw _ uw _ vw _ uw _ vw ki kj ki kj).mp lt)).elim
      · have lt := (ordered l lw k kw _ uw _ vw _ uw _ vw lu lv ki kj).mpr lk
        exact (KP.mem_irrefl_d K k ((ordered k kw k kw _ uw _ vw _ uw _ vw ki kj ki kj).mp lt)).elim
    have sq' : Oc_square_d w P w H := by
      refine ⟨ow,sq.2.1,ow,fn0_of_function_l K fn,?_,?_⟩
      · intro k kw
        obtain ⟨i,iw,ki⟩ := ff.2.1 k kw
        obtain ⟨j,jw,kj⟩ := gg.2.1 k kw
        obtain ⟨p,ij⟩ := J.total i j
        have hp := (cart p).mpr ⟨i,iw,j,jw,ij⟩
        exact ⟨p,hp,(read _ _).mpr ⟨hp,i,iw,j,jw,ij,ki,kj⟩⟩
      intro p _ q _ k kw l lw pk ql
      obtain ⟨_,a,aw,b,bw,ab,ka,kb⟩ := (read _ _).mp pk
      obtain ⟨_,c,cw,d,dw,cd,lc,ld⟩ := (read _ _).mp ql
      exact (numOrder aw bw cw dw ab cd).trans (ordered k kw l lw a aw b bw c cw d dw ka kb lc ld)
    refine ⟨ff,gg,fun k i j => ⟨?_,?_⟩⟩
    · rintro ⟨ki,kj⟩
      obtain ⟨_,iw⟩ := ff.bound_l ki
      have jw := (gg.bound_l kj).2
      obtain ⟨p,ij⟩ := J.total i j
      have hp := (cart p).mpr ⟨i,iw,j,jw,ij⟩
      exact ⟨iw,jw,((sq'.codes_l Z i j k).mpr ⟨p,hp,ij,(read _ _).mpr ⟨hp,i,iw,j,jw,ij,ki,kj⟩⟩).1⟩
    rintro ⟨iw,jw,ij⟩
    obtain ⟨p,_,ab,pk⟩ := (sq'.codes_l Z i j k).mp ⟨ij,oc_pair_natural_l J Z hw iw jw ij⟩
    obtain ⟨_,u,_,v,_,uv,ku,kv⟩ := (read _ _).mp pk
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab uv
    exact ⟨ku,kv⟩
  intro idx
  constructor
  · intro i iw j jw
    obtain ⟨k,ij⟩ := oc_pair_exists_l J Z (ow.mem iw) (ow.mem jw)
    exact ⟨k,oc_pair_natural_l J Z hw iw jw ij,(idx.read k i j).mpr ⟨iw,jw,ij⟩⟩
  intro k kw l lw a aw b bw c cw d dw ka kb lc ld
  obtain ⟨_,_,ab⟩ := (idx.read k a b).mp ⟨ka,kb⟩
  obtain ⟨_,_,cd⟩ := (idx.read l c d).mp ⟨lc,ld⟩
  obtain ⟨p,hp,pa,pk⟩ := (sq.codes_l Z a b k).mp ⟨ab,kw⟩
  obtain ⟨q,hq,qa,ql⟩ := (sq.codes_l Z c d l).mp ⟨cd,lw⟩
  exact (numOrder aw bw cw dw pa qa).symm.trans (sq.2.2.2.2.2 p hp q hq k kw l lw pk ql)


private noncomputable def intrinsic_m : Formula 1 2 := .conj (kc_all_m (.bound 0) (kc_all_m (.bound 1) (kc_some_m (.bound 2) (.conj (rd_entry0_m (.bound 0) (.bound 2) (.bound 3)) (rd_entry0_m (.bound 0) (.bound 1) (.bound 4)))))) (kc_all_m (.bound 0) (kc_all_m (.bound 1) (kc_all_m (.bound 2) (kc_all_m (.bound 3) (kc_all_m (.bound 4) (kc_all_m (.bound 5) (.imp (rd_entry0_m (.bound 5) (.bound 3) (.bound 6)) (.imp (rd_entry0_m (.bound 5) (.bound 2) (.bound 7)) (.imp (rd_entry0_m (.bound 4) (.bound 1) (.bound 6)) (.imp (rd_entry0_m (.bound 4) (.bound 0) (.bound 7)) (.iff (kc_some_m (.bound 6) (kc_some_m (.bound 7) (ghLex6_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0)))) (.mem (.bound 5) (.bound 4)))))))))))))

private theorem intrinsic_closed : intrinsic_m.FreeClosed := by
  unfold intrinsic_m
  first | exact ⟨kc_all_closed_l _ _ rfl (kc_all_closed_l _ _ rfl (kc_some_closed_l _ _ rfl ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩)),
    kc_all_closed_l _ _ rfl (kc_all_closed_l _ _ rfl (kc_all_closed_l _ _ rfl (kc_all_closed_l _ _ rfl (kc_all_closed_l _ _ rfl (kc_all_closed_l _ _ rfl (show _ from ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,kc_some_closed_l _ _ rfl (kc_some_closed_l _ _ rfl (ghLex6_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)),rfl,rfl⟩))))))⟩

private theorem intrinsic_delta : intrinsic_m.IsDelta0 :=
  .conj (kc_all_delta_l (kc_all_delta_l (kc_some_delta_l (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))
    (kc_all_delta_l (kc_all_delta_l (kc_all_delta_l (kc_all_delta_l (kc_all_delta_l (kc_all_delta_l (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.iff (kc_some_delta_l (kc_some_delta_l (lex6_delta ..))) (.mem ..))))))))))))

include Z in
private theorem intrinsic_read (z : M.Domain) (ff : Fn0_d w w f) :
    Formula.satisfies (⟨fun j => [f,g].get j,fun _ => z⟩ : Env M 2) intrinsic_m ↔
      GhCoordinatesIntrinsic (M:=M) w f g := by
  let ρ : Env M 2 := ⟨fun j => [f,g].get j,fun _ => z⟩
  change Formula.satisfies ρ _ ↔ _
  have h0 : Fn0_d w w ((.bound 0 : Term 2).eval ρ) := ff
  have h1 x0 : Fn0_d w w ((.bound 1 : Term 3).eval ((ρ.push x0))) := ff
  have h2 x0 x1 : Fn0_d w w ((.bound 2 : Term 4).eval (((ρ.push x0).push x1))) := ff
  have h3 x0 x1 x2 : Fn0_d w w ((.bound 3 : Term 5).eval ((((ρ.push x0).push x1).push x2))) := ff
  have h4 x0 x1 x2 x3 : Fn0_d w w ((.bound 4 : Term 6).eval (((((ρ.push x0).push x1).push x2).push x3))) := ff
  have h5 x0 x1 x2 x3 x4 : Fn0_d w w ((.bound 5 : Term 7).eval ((((((ρ.push x0).push x1).push x2).push x3).push x4))) := ff
  have h6 x0 x1 x2 x3 x4 x5 : Fn0_d w w ((.bound 6 : Term 8).eval (((((((ρ.push x0).push x1).push x2).push x3).push x4).push x5))) := ff
  have h7 x0 x1 x2 x3 x4 x5 x6 : Fn0_d w w ((.bound 7 : Term 9).eval ((((((((ρ.push x0).push x1).push x2).push x3).push x4).push x5).push x6))) := ff
  simp only [intrinsic_m,GhCoordinatesIntrinsic,GhNumOrder,Formula.satisfies_conj_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,kc_all_sat_l _ _ _ h0,kc_all_sat_l _ _ _ (h1 _),kc_all_sat_l _ _ _ (h2 _ _),kc_all_sat_l _ _ _ (h3 _ _ _),kc_all_sat_l _ _ _ (h4 _ _ _ _),kc_all_sat_l _ _ _ (h5 _ _ _ _ _),kc_some_sat_l _ _ _ (h2 _ _),kc_some_sat_l _ _ _ (h6 _ _ _ _ _ _),kc_some_sat_l _ _ _ (h7 _ _ _ _ _ _ _),
    rd_entry0_sat_l Z.1,ghLex6_sat_l Z]
  rfl

/-- Any real-language matrix in the slots x,f,g can use x alone when f,g are
the canonical coordinate maps. The candidate predicate E is unchanged. -/
noncomputable def ghUnaryMatrix (u : Rt_form_m 3) : Rt_form_m 1 :=
  .existsR (.existsR (.conj
    (kc_rt_rename_m (.bounded intrinsic_m intrinsic_closed intrinsic_delta) (fun i => [1,0].get i))
    (kc_rt_rename_m u (fun i => [2,1,0].get i))))

theorem gh_unary_matrix_iff {E x : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (u : Rt_form_m 3) :
    Rt_truth_d E R (ghUnaryMatrix u) (fun _ => x) ↔ Rt_truth_d E R u (fun i => [x,f,g].get i) := by
  have read (a b : M.Domain) (ar : M.mem a R) (br : M.mem b R) :
      Rt_truth_d E R (.conj
        (kc_rt_rename_m (.bounded intrinsic_m intrinsic_closed intrinsic_delta) (fun i => [1,0].get i))
        (kc_rt_rename_m u (fun i => [2,1,0].get i))) (Fin.cases b (Fin.cases a (fun _ : Fin 1 => x))) ↔
        Kc_index_d J w a b ∧ Rt_truth_d E R u (fun i => [x,a,b].get i) := by
    let v : Fin 3 → M.Domain := Fin.cases b (Fin.cases a (fun _ : Fin 1 => x))
    have e1 : v ∘ (fun (i : Fin 2) => ([1,0] : List (Fin 3)).get i) = fun i => [a,b].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
    have e2 : v ∘ (fun (i : Fin 3) => ([2,1,0] : List (Fin 3)).get i) = fun i => [x,a,b].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    change (_ ∧ _) ↔ _
    rw [kc_rt_rename_truth_l,kc_rt_rename_truth_l,e1,e2]
    have ff := fn0_of_function_l K ((real.2 _).mp ar)
    exact and_congr ((intrinsic_read Z E ff).trans
      (gh_coordinates_intrinsic_iff Z real.1 ff (fn0_of_function_l K ((real.2 _).mp br)))) Iff.rfl
  constructor
  · rintro ⟨a,ar,b,br,pass⟩
    obtain ⟨ok,sol⟩ := (read a b ar br).mp pass
    obtain ⟨rfl,rfl⟩ := gh_index_unique Z ok idx
    exact sol
  intro sol
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  exact ⟨f,fr,g,gr,(read f g fr gr).mpr ⟨idx,sol⟩⟩

#print axioms gh_unary_matrix_iff

#print axioms gh_coordinates_intrinsic_iff
end UltimateL.Intro.RankMarker
