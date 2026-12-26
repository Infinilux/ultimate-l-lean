import UltimateL_WoodinGHNormCanonicalFamily

/-! A certificate comparing ranks across different name structures
can use the same one-point predecessor recursion as the paper proof.
The correctness proof uses two least INTERNAL ordinals (max, then min)
so that swapping the two components never invalidates induction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhNormActualRank (X δ F P : M.Domain) : Prop where
  ordinal : M.IsOrdinal δ
  graph : Fn0_d X δ F
  predecessors : ∀ b j, Rd_entry_d b j F → ∀ k, M.mem k j →
    ∃ c, Rd_entry_d c k F ∧ Rd_entry_d c b P
  decreases : ∀ c b k j, Rd_entry_d c k F → Rd_entry_d b j F → Rd_entry_d c b P → M.mem k j

theorem gh_norm_actual_rank_of_collapse {X δ F P : M.Domain}
    (ord : M.IsOrdinal δ) (h : Wc_map_d X P δ F) : GhNormActualRank (M:=M) X δ F P := by
  refine ⟨ord,h.function,?_,?_⟩
  · intro b j bj k kj
    obtain ⟨bx,jd⟩ := h.function.bound_l bj
    have kd := h.transitive j jd k kj
    obtain ⟨c,_,cp,ck⟩ := (h.equation b bx j jd bj k kd).mp kj
    exact ⟨c,ck,cp⟩
  · intro c b k j ck bj cp
    obtain ⟨cx,kd⟩ := h.function.bound_l ck
    obtain ⟨bx,jd⟩ := h.function.bound_l bj
    exact (h.equation b bx j jd bj k kd).mpr ⟨c,cx,cp,ck⟩

set_predicate GhNormRankRecursor / ghNormRankRecursor_m (X P J₀) in M :=
  ⟪∀ a ∈ X, ∀ b ∈ X, rd_entry0_sat_l(a,b,J₀) ↔
    ∃ c ∈ X, rd_entry0_sat_l(c,b,P) ∧ ¬ rd_entry0_sat_l(c,a,J₀)⟫

private set_predicate GhNormRankMismatch / ghNormRankMismatch_m (Q a b i j) in M :=
  ⟪(rd_entry0_sat_l(a,b,Q) ∧ ¬ i ∈ j) ∨ (¬ rd_entry0_sat_l(a,b,Q) ∧ i ∈ j)⟫

private set_predicate GhNormSortedKey / ghNormSortedKey_m (h l i j) in M using Z.1 :=
  ⟪(i ∈ j ∧ Formula.satisfies_extensionalEq_iff_eq(h,j) ∧ Formula.satisfies_extensionalEq_iff_eq(l,i)) ∨
    ((j ∈ i ∨ Formula.satisfies_extensionalEq_iff_eq(i,j)) ∧ Formula.satisfies_extensionalEq_iff_eq(h,i) ∧
      Formula.satisfies_extensionalEq_iff_eq(l,j))⟫

private set_predicate GhNormBadKey / ghNormBadKey_m (X δ F Q h l) in M using Z.1 :=
  ⟪∃ a ∈ X, ∃ b ∈ X, ∃ i ∈ δ, ∃ j ∈ δ,
    rd_entry0_sat_l(a,i,F) ∧ rd_entry0_sat_l(b,j,F) ∧
    GhNormSortedKey(h,l,i,j) ∧ GhNormRankMismatch(Q,a,b,i,j)⟫

set_option maxHeartbeats 1450000 in
include Z in
theorem gh_norm_rank_recursor_correct {X δ F P Q : M.Domain}
    (rk : GhNormActualRank (M:=M) X δ F P) (rec : GhNormRankRecursor (M:=M) X P Q) :
    ∀ a b i j, Rd_entry_d a i F → Rd_entry_d b j F → (Rd_entry_d a b Q ↔ M.mem i j) := by
  have key_of_bad {a b i j : M.Domain} (fa : Rd_entry_d a i F) (fb : Rd_entry_d b j F)
      (bad : GhNormRankMismatch (M:=M) Q a b i j) :
      ∃ h l, M.mem h δ ∧ M.mem l δ ∧ GhNormBadKey (M:=M) X δ F Q h l := by
    obtain ⟨ax,id⟩ := rk.graph.bound_l fa
    obtain ⟨bx,jd⟩ := rk.graph.bound_l fb
    rcases rk.ordinal.compare_eq_l Z.1 id jd with eq|lt|gt
    · exact ⟨i,j,id,jd,a,ax,b,bx,i,id,j,jd,fa,fb,.inr ⟨.inr eq,rfl,rfl⟩,bad⟩
    · exact ⟨j,i,jd,id,a,ax,b,bx,i,id,j,jd,fa,fb,.inl ⟨lt,rfl,rfl⟩,bad⟩
    · exact ⟨i,j,id,jd,a,ax,b,bx,i,id,j,jd,fa,fb,.inr ⟨.inl gt,rfl,rfl⟩,bad⟩
  have good_of_no {a b i j : M.Domain} (h : ¬ GhNormRankMismatch (M:=M) Q a b i j) :
      Rd_entry_d a b Q ↔ M.mem i j := by
    constructor
    · intro q
      exact Classical.byContradiction (fun n => h (.inl ⟨q,n⟩))
    · intro lt
      exact Classical.byContradiction (fun n => h (.inr ⟨n,lt⟩))
  intro a b i j fa fb
  apply good_of_no
  intro bad
  obtain ⟨h,l,hd,ld,first⟩ := key_of_bad fa fb bad
  obtainₛ A,ar := ⟪h ∈ δ | ∃ l ∈ δ, GhNormBadKey(X,δ,F,Q,h,l)⟫
  obtain ⟨h,ha,hmin⟩ := KP.mem_minimal_exists_d K ⟨h,(ar h).mpr ⟨hd,l,ld,first⟩⟩
  obtain ⟨hd,l,ld,hl⟩ := (ar h).mp ha
  obtainₛ B,br := ⟪l ∈ δ | GhNormBadKey(X,δ,F,Q,h,l)⟫
  obtain ⟨l,lb,lmin⟩ := KP.mem_minimal_exists_d K ⟨l,(br l).mpr ⟨ld,hl⟩⟩
  obtain ⟨ld,bad⟩ := (br l).mp lb
  obtain ⟨a,ax,b,bx,i,id,j,jd,fa,fb,sort,no⟩ := bad
  have smallerH {x n : M.Domain} (xd : M.mem x δ) (nd : M.mem n δ)
      (lt : M.mem x h) (bad : GhNormBadKey (M:=M) X δ F Q x n) : False :=
    hmin x ((ar x).mpr ⟨xd,n,nd,bad⟩) lt
  have smallerL {n : M.Domain} (nd : M.mem n δ)
      (lt : M.mem n l) (bad : GhNormBadKey (M:=M) X δ F Q h n) : False :=
    lmin n ((br n).mpr ⟨nd,bad⟩) lt
  have prev {c j' : M.Domain} (fc : Rd_entry_d c j' F) (lp : M.mem j' j) :
      Rd_entry_d c a Q ↔ M.mem j' i := by
    obtain ⟨cx,j'd⟩ := rk.graph.bound_l fc
    apply good_of_no
    intro n
    rcases sort with ⟨ij,rfl,rfl⟩|⟨ji,rfl,rfl⟩
    · rcases rk.ordinal.compare_eq_l Z.1 j'd id with eq|xlt|xgt
      · exact smallerH j'd id (eq.symm ▸ ij)
          ⟨c,cx,a,ax,j',j'd,l,id,fc,fa,.inr ⟨.inr eq,rfl,rfl⟩,n⟩
      · exact smallerH id j'd ij
          ⟨c,cx,a,ax,j',j'd,l,id,fc,fa,.inl ⟨xlt,rfl,rfl⟩,n⟩
      · exact smallerH j'd id lp
          ⟨c,cx,a,ax,j',j'd,l,id,fc,fa,.inr ⟨.inl xgt,rfl,rfl⟩,n⟩
    · have lti : M.mem j' h := ji.elim
        (fun ji => (rk.ordinal.mem id).transitive _ ji _ lp) (fun e => e.symm ▸ lp)
      exact smallerL j'd lp
        ⟨c,cx,a,ax,j',j'd,h,id,fc,fa,.inl ⟨lti,rfl,rfl⟩,n⟩
  rcases no with ⟨yes,ni⟩|⟨nq,ij⟩
  · obtain ⟨c,cx,cb,h⟩ := (rec a ax b bx).mp yes
    obtain ⟨j',j'd,fc⟩ := rk.graph.2.1 c cx
    have lp := rk.decreases c b j' j fc fb cb
    have not := fun lti => h ((prev fc lp).mpr lti)
    rcases rk.ordinal.compare_eq_l Z.1 id j'd with eq|lt|gt
    · exact ni (eq.symm ▸ lp)
    · exact ni ((rk.ordinal.mem jd).transitive _ lp _ lt)
    · exact not gt
  · obtain ⟨c,fc,cb⟩ := rk.predecessors b j fb i ij
    apply nq ((rec a ax b bx).mpr ⟨c,(rk.graph.bound_l fc).1,cb,?_⟩)
    exact fun h => KP.mem_irrefl_d K i ((prev fc ij).mp h)

include Z in
theorem gh_norm_rank_recursor_exists {X δ F P : M.Domain}
    (rk : GhNormActualRank (M:=M) X δ F P) :
    ∃ Q, GhNormRankRecursor (M:=M) X P Q ∧
      ∀ a b i j, Rd_entry_d a i F → Rd_entry_d b j F → (Rd_entry_d a b Q ↔ M.mem i j) := by
  obtainₛ Q,_rel,read := ⟪a,b ∈ X | ∃ i ∈ δ, ∃ j ∈ δ,
    rd_entry0_sat_l(a,i,F) ∧ rd_entry0_sat_l(b,j,F) ∧ i ∈ j⟫ using J
  have law a b i j (fa : Rd_entry_d a i F) (fb : Rd_entry_d b j F) :
      Rd_entry_d a b Q ↔ M.mem i j := by
    obtain ⟨ax,id⟩ := rk.graph.bound_l fa
    obtain ⟨bx,jd⟩ := rk.graph.bound_l fb
    refine ⟨?_,fun lt => (read a b).mpr ⟨ax,bx,i,id,j,jd,fa,fb,lt⟩⟩
    rintro h
    obtain ⟨_,_,i',_,j',_,fa',fb',lt⟩ := (read a b).mp h
    obtain rfl := (fn0_function_l K rk.graph).1.2 a i i' fa fa'
    obtain rfl := (fn0_function_l K rk.graph).1.2 b j j' fb fb'
    exact lt
  refine ⟨Q,?_,law⟩
  intro a ax b bx
  obtain ⟨i,id,fa⟩ := rk.graph.2.1 a ax
  obtain ⟨j,jd,fb⟩ := rk.graph.2.1 b bx
  constructor
  · intro ab
    have lt := (law a b i j fa fb).mp ab
    obtain ⟨c,fc,cb⟩ := rk.predecessors b j fb i lt
    exact ⟨c,(rk.graph.bound_l fc).1,cb,
      fun ca => KP.mem_irrefl_d K i ((law c a i i fc fa).mp ca)⟩
  · rintro ⟨c,cx,cb,ca⟩
    obtain ⟨k,kd,fc⟩ := rk.graph.2.1 c cx
    have lt := rk.decreases c b k j fc fb cb
    rcases rk.ordinal.compare_eq_l Z.1 id kd with eq|l|g
    · exact (law a b i j fa fb).mpr (eq.symm ▸ lt)
    · exact (law a b i j fa fb).mpr ((rk.ordinal.mem jd).transitive _ lt _ l)
    · exact (ca ((law c a k i fc fa).mpr g)).elim

#print axioms gh_norm_rank_recursor_correct
#print axioms gh_norm_rank_recursor_exists
end UltimateL.Intro.RankMarker
