import UltimateL_WoodinGHMartinScoreThread
import UltimateL_WoodinGHMartinScoreMerge
import UltimateL_WoodinGHMartinWordLanes

/-! The good-code half of the actual Martin--Steel amalgamation.
An embedding of Lipschitz strategies fixes the relevant input
cylinders, so restriction gives a literal comparison payoff at the
same source norm, ranked in the common (not local) ordinal carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_ms_good_from_embedding {w R I e A f x y : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I)
    (num : M.IsSetFunctionFromTo J e I w) (ff : M.IsSetFunctionFromTo J f R R)
    (yf : Fn0_d w w y)
    (embed : ∀ p q a b, Rd_entry_d p q f → M.mem a R → M.mem b R →
      GhMSEval (M:=M) w e x p a → GhMSEval (M:=M) w e y q b → a = b)
    (good : GhMSGood (M:=M) w R e A y) :
    GhMSGood (M:=M) w R e A x := by
  intro p pr a ar ev
  obtain ⟨q,qr,pq⟩ := ff.2.2 p pr
  obtain ⟨b,bf,ev'⟩ := gh_martin_eval_exists Z real.1 idx num yf
    (fn0_of_function_l K ((real.2 q).mp qr))
  have br := (real.2 b).mpr (fn0_function_l K bf)
  exact (embed p q a b pq ar br ev ev').symm ▸ good q qr b br ev'

set_option maxHeartbeats 1700000 in
private theorem ms_cylinder_compare {w R e n s f x y V P Q : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w) (sf : Fn0_d w w s)
    (ff : M.IsSetFunctionFromTo J f R R) (norm : M.IsSetFunction J V)
    (fixes : ∀ p q a, Rd_entry_d p q f → GhMSPaste Z w n s a p → GhMartinAgree (M:=M) n p q)
    (causal : ∀ i, M.mem i w → ∀ p q p' q', Rd_entry_d p q f → Rd_entry_d p' q' f →
      GhMartinAgree (M:=M) i p p' → GhMartinAgree (M:=M) i q q')
    (embed : ∀ p q a b, Rd_entry_d p q f → M.mem a R → M.mem b R →
      GhMSEval (M:=M) w e x p a → GhMSEval (M:=M) w e y q b → a = b)
    (left : ∀ t a, Rd_entry_d t a P ↔ M.mem t R ∧ GhMSValue Z w R n s e x V t a)
    (right : ∀ t a, Rd_entry_d t a Q ↔ M.mem t R ∧ GhMSValue Z w R n s e y V t a) :
    GhMSCompare Z w R P Q := by
  obtain ⟨g,gf,gr,through⟩ := gh_martin_cylinder_response Z real nw sf
    (fn0_of_function_l K ff) fixes causal
  refine ⟨g,⟨fn0_function_l K gf,?_⟩,?_⟩
  · intro i iw p pr p' p'r q qr q' q'r pq pq' near j ji d jd
    have pw : M.mem j w := real.1.transitive K i iw j ji
    have same : GhMartinAgree (M:=M) i p p' := by
      intro j ji d
      constructor
      · exact near j ji d
      · intro jd
        obtain ⟨b,_,jb⟩ := ((real.2 p).mp pr).2.2 j (real.1.transitive K i iw j ji)
        have eq : b = d := ((real.2 p').mp p'r).1.2 _ _ _ (near j ji b jb) jd
        exact eq ▸ jb
    exact (through i iw p q p' q' pq pq' same j ji d).mp jd
  · intro t t' a b tt' ta t'b
    obtain ⟨_,_,p,pr,q,qr,tp,pq,tq⟩ := (gr t t').mp tt'
    obtain ⟨_,p',p'r,v,vr,tp',ev,va⟩ := (left t a).mp ta
    obtain ⟨_,q',q'r,z,zr,tq',ev',zb⟩ := (right t' b).mp t'b
    have ep : p' = p := gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 p').mp p'r))
      (fn0_of_function_l K ((real.2 p).mp pr)) tp' tp
    have eq : q' = q := gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 q').mp q'r))
      (fn0_of_function_l K ((real.2 q).mp qr)) tq' tq
    have vz : v = z := embed p q v z pq vr zr (ep ▸ ev) (eq ▸ ev')
    exact .inl (norm.2 _ _ _ va (vz.symm ▸ zb))

private theorem ms_fix_score_cylinder {w R n s u f : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w) (sf : Fn0_d w w s) (uf : Fn0_d n w u)
    (us : M.MemberSubset u s) (ff : M.IsSetFunctionFromTo J f R R)
    (fix : ∀ p q, Rd_entry_d p q f → M.MemberSubset u p → M.MemberSubset u q)
    {p q a : M.Domain} (pq : Rd_entry_d p q f) (pa : GhMSPaste Z w n s a p) :
    GhMartinAgree (M:=M) n p q := by
  have pf := (real.2 p).mp (ff.input_mem_of_pairMember pq)
  have qf := (real.2 q).mp (ff.output_mem_of_pairMember pq)
  have ufr := fn0_function_l K uf
  have cut := (ds_restrict_iff_l J ufr (fn0_function_l K sf).1).mpr us
  have up : M.MemberSubset u p := by
    intro v vu
    obtain ⟨i,in',d,_,pair⟩ := uf.1 v vu
    have iw := real.1.transitive K n nw i in'
    have is' := ((cut.2 i d).mp ⟨v,pair,vu⟩).2
    obtain ⟨b,pair',bp⟩ := (pa i iw d).mpr (.inl ⟨in',is'⟩)
    exact J.unique pair' pair ▸ bp
  have up' := (ds_restrict_iff_l J ufr pf.1).mpr up
  have uq' := (ds_restrict_iff_l J ufr qf.1).mpr (fix p q pq up)
  intro i in' d
  exact ((up'.2 i d).trans (and_iff_right in')).symm.trans
    ((uq'.2 i d).trans (and_iff_right in'))

set_option maxHeartbeats 1700000 in
theorem gh_ms_common_scores_embed {w R I e N X F η Y n f x y h g : M.Domain}
    (real : Baire_d J w R) (enum : M.IsSetBijectionFromTo J e I w)
    (ord : M.IsOrdinal η) (fr : M.IsSetFunctionFromTo J F X η)
    (norms : ∀ d V, Rd_entry_d d V N → M.IsSetFunction J V)
    (unique : ∀ n V V', Rd_entry_d n V N → Rd_entry_d n V' N → V = V')
    (scores : ∀ σ G i a, Rd_entry_d σ G Y →
      (Rd_entry_d i a G ↔ M.mem i w ∧ GhMSCommonCoordinate Z w R I e N X F σ i a))
    (rank : ∀ P Q a b, Rd_entry_d P a F → Rd_entry_d Q b F → (GhMSCompare Z w R P Q ↔ a = b ∨ M.mem a b))
    (ff : M.IsSetFunctionFromTo J f R R)
    (causal : ∀ i, M.mem i w → ∀ p q p' q', Rd_entry_d p q f → Rd_entry_d p' q' f →
      GhMartinAgree (M:=M) i p p' → GhMartinAgree (M:=M) i q q')
    (fix : ∀ i u, M.mem i n → Rd_entry_d u i e → ∀ p q, Rd_entry_d p q f →
      M.MemberSubset u p → M.MemberSubset u q)
    (embed : ∀ p q a b, Rd_entry_d p q f → M.mem a R → M.mem b R →
      GhMSEval (M:=M) w e x p a → GhMSEval (M:=M) w e y q b → a = b)
    (xh : Rd_entry_d x h Y) (yg : Rd_entry_d y g Y) :
    GhMSVectorLE (M:=M) n h g := by
  intro i in' a b ia ib
  obtain ⟨_,u,_,d,dw,s,sr,V,P,_,ui,uf,us,dV,pr,pa⟩ := (scores x h i a xh).mp ia
  have sf := fn0_of_function_l K ((real.2 s).mp sr)
  have cut := (ds_restrict_iff_l J (fn0_function_l K uf) (fn0_function_l K sf).1).mpr us
  obtain ⟨Q,qb,qr⟩ := gh_ms_common_score_align Z real enum unique
    ((scores y g i b yg).mp ib).2 ui uf cut dV
  have cmp := ms_cylinder_compare Z real dw sf ff (norms d V dV)
    (fun _ _ _ => ms_fix_score_cylinder Z real dw sf uf us ff (fix i u in' ui)) causal embed pr qr
  rcases (rank P Q a b pa qb).mp cmp with eq | lt
  · exact eq ▸ fun _ => id
  · exact (ord.mem (fr.output_mem_of_pairMember qb)).transitive.memberSubset lt

#print axioms gh_ms_good_from_embedding
#print axioms gh_ms_common_scores_embed
end UltimateL.Intro.RankMarker
