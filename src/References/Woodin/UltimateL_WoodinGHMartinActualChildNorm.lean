import UltimateL_WoodinGHMartinNormRank
import UltimateL_WoodinGHMartinFixedNormMoves
import UltimateL_WoodinGHConeBound
import UltimateL_WoodinGHMartinStrategyThread

/-! One actual first move into the child stem, while the source norm
is unchanged. This identifies the generic cylinder section with the
profile of a real extended stem, rather than changing φ_d to φ_{d+1}. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_ms_paste_same_stem {w n s s' x y : M.Domain} (same : GhAgree (M := M) n s s') :
    GhMSPaste Z w n s x y ↔ GhMSPaste Z w n s' x y := by
  constructor
  · intro h i iw a
    exact (h i iw a).trans (or_congr (and_congr_right (fun hin => same i hin a)) Iff.rfl)
  · intro h i iw a
    exact (h i iw a).trans (or_congr (and_congr_right (fun hin => (same i hin a).symm)) Iff.rfl)

/- The existing native addition lemma reads a child paste as a
parent paste of the continued input. Uniqueness reverses it. -/
set_option maxHeartbeats 1300000 in
theorem gh_ms_paste_cons_child {w R n m z d s x r t : M.Domain}
    (real : Baire_d J w R) (zero : ∀ a, ¬ M.mem a z) (nw : M.mem n w) (nm : M.SuccessorOf m n)
    (sf : Fn0_d w w s) (nd : Rd_entry_d n d s) (xr : M.mem x R) (rr : M.mem r R) (tr : M.mem t R)
    (cons : Cons_d J z d x r) (paste : GhMSPaste Z w n s r t) : GhMSPaste Z w m s x t := by
  obtain ⟨m',nm',m'w⟩ := real.1.1.2 n nw
  have mw : M.mem m w := (nm'.eq Z.1 nm) ▸ m'w
  obtain ⟨v,vr,big⟩ := gh_martin_paste_exists Z real mw sf (fn0_of_function_l K ((real.2 x).mp xr))
  have head : GhMSHead (M := M) z d x r := by
    refine ⟨(cons.2 z d).mpr (.inl ⟨rfl,rfl⟩),?_⟩
    intro i j a b ij ia jb
    have iw := ((real.2 x).mp xr).input_mem_of_pairMember ia
    exact ((real.2 x).mp xr).1.2 i a b ia ((cons.successor_l J Z real.1 zero iw ij).mp jb)
  have vf := fn0_of_function_l K ((real.2 v).mp vr)
  have small := gh_martin_paste_shift Z real nw mw nm zero sf (fn0_of_function_l K ((real.2 r).mp rr)) vf nd head big
  exact gh_martin_paste_unique Z vf (fn0_of_function_l K ((real.2 t).mp tr)) small paste ▸ big

/- The actual child strategy-code payoff has exactly the same value
as the parent payoff after prepending the chosen first input move. -/
set_option maxHeartbeats 1700000 in
theorem gh_ms_star_child_value {w R e n m z d s s' N σ x r a : M.Domain}
    (real : Baire_d J w R) (zero : ∀ k, ¬ M.mem k z) (nw : M.mem n w) (nm : M.SuccessorOf m n)
    (sf : Fn0_d w w s) (s'f : Fn0_d w w s') (xr : M.mem x R) (rs : M.mem r R)
    (same : GhAgree (M := M) n s s') (nd : Rd_entry_d n d s') (c : Cons_d J z d x r) :
    GhMSValue Z w R n s e σ N r a ↔ GhMSValue Z w R m s' e σ N x a := by
  constructor
  · rintro ⟨t,tr,y,yr,p,ev,ya⟩
    exact ⟨t,tr,y,yr,gh_ms_paste_cons_child Z real zero nw nm s'f nd xr rs tr c
      ((gh_ms_paste_same_stem Z same).mp p),ev,ya⟩
  · rintro ⟨t,tr,y,yr,p,ev,ya⟩
    obtain ⟨v,vr,old⟩ := gh_martin_paste_exists Z real nw sf (fn0_of_function_l K ((real.2 r).mp rs))
    have vnew := gh_ms_paste_cons_child Z real zero nw nm s'f nd xr rs vr c ((gh_ms_paste_same_stem Z same).mp old)
    obtain rfl := gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 t).mp tr))
      (fn0_of_function_l K ((real.2 v).mp vr)) p vnew
    exact ⟨t,tr,y,yr,old,ev,ya⟩


/-- A child profile is evaluated at the actual extended stem, with
its last digit the chosen move and with no change to the source norm. -/
def GhMSActualChildPayoff (w R e n m s N δ σ i F : M.Domain) : Prop :=
  ∃ s', Fn0_d w w s' ∧ GhAgree (M := M) n s s' ∧ Rd_entry_d n i s' ∧
    M.IsSetFunctionFromTo J F R δ ∧ ∀ x a, M.mem x R →
      (Rd_entry_d x a F ↔ GhMSValue Z w R m s' e σ N x a)

/- Identify each actual section of a parent payoff with its literal
child-stem payoff and show that any candidate reading that child is
that same function. No coherence between different source norms is
assumed. -/
set_option maxHeartbeats 1700000 in
theorem gh_ms_actual_child_sections {w R e n m z s N δ σ A S : M.Domain}
    (real : Baire_d J w R) (zero : ∀ a, ¬ M.mem a z) (nw : M.mem n w) (nm : M.SuccessorOf m n)
    (sf : Fn0_d w w s)
    (parent : ∀ x a, M.mem x R → (Rd_entry_d x a A ↔ GhMSValue Z w R n s e σ N x a))
    (sections : GhMSNormSections Z w R δ z A S)
    {i C : M.Domain} (iw : M.mem i w) (iC : Rd_entry_d i C S) :
    GhMSActualChildPayoff Z w R e n m s N δ σ i C ∧
      ∀ P, GhMSActualChildPayoff Z w R e n m s N δ σ i P → P = C := by
  have cf := sections.func i C iC
  have law {s'} (s'f : Fn0_d w w s') (same : GhAgree (M := M) n s s') (ni : Rd_entry_d n i s')
      (x a) (xr : M.mem x R) :
      Rd_entry_d x a C ↔ GhMSValue Z w R m s' e σ N x a := by
    obtain ⟨t,tf,c⟩ := cons_omega_l J Z real.1 zero iw ((real.2 x).mp xr)
    have tr := (real.2 t).mpr tf
    exact (sections.read i C x t a iC xr c).trans ((parent t a tr).trans
      (gh_ms_star_child_value Z real zero nw nm sf s'f xr tr same ni c))
  obtain ⟨u,uf,cut,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K sf) nw
  obtain ⟨s',s'f,cut',ni⟩ := ds_extend_l J Z real.1 nw uf iw
  have same : GhAgree (M := M) n s s' := fun k kn a =>
    ((cut.2 k a).trans (and_iff_right kn)).symm.trans ((cut'.2 k a).trans (and_iff_right kn))
  refine ⟨⟨s',fn0_of_function_l K s'f,same,ni,cf,law (fn0_of_function_l K s'f) same ni⟩,?_⟩
  rintro P ⟨v,vf,same',ni',pf,pread⟩
  refine pf.1.1.eq_of_pairMember_iff Z.1 cf.1.1 (fun x a => ?_)
  by_cases xr : M.mem x R
  · exact (pread x a xr).trans (law vf same' ni' x a xr).symm
  · exact iff_of_false (fun h => xr (pf.input_mem_of_pairMember h)) (fun h => xr (cf.input_mem_of_pairMember h))

/- The exact two-index recursion at a real strategy-code stem. Both
child profiles still use the parent source norm N=φ_d, even though
the stem's length has increased from n to m. -/
set_option maxHeartbeats 1900000 in
theorem gh_ms_star_compare_first_moves_actual {w R e n m z s N δ σ τ A B : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (zero : ∀ a, ¬ M.mem a z)
    (nw : M.mem n w) (nm : M.SuccessorOf m n) (sf : Fn0_d w w s)
    (af : M.IsSetFunctionFromTo J A R δ) (bf : M.IsSetFunctionFromTo J B R δ)
    (first : ∀ x a, M.mem x R → (Rd_entry_d x a A ↔ GhMSValue Z w R n s e σ N x a))
    (second : ∀ x a, M.mem x R → (Rd_entry_d x a B ↔ GhMSValue Z w R n s e τ N x a)) :
    GhMSCompare Z w R A B ↔ ∀ i, M.mem i w → ∃ j, M.mem j w ∧ ∃ C D,
      GhMSActualChildPayoff Z w R e n m s N δ σ i C ∧ GhMSActualChildPayoff Z w R e n m s N δ τ j D ∧
      GhMSCompare Z w R C D := by
  obtain ⟨S,sA⟩ := gh_ms_norm_sections Z real zero af
  obtain ⟨T,sB⟩ := gh_ms_norm_sections Z real zero bf
  refine (gh_ms_compare_first_moves Z real dc zero sA sB).trans ⟨?_,?_⟩
  · intro h i iw
    obtain ⟨j,jw,C,D,iC,jD,cmp⟩ := h i iw
    exact ⟨j,jw,C,D,(gh_ms_actual_child_sections Z real zero nw nm sf first sA iw iC).1,
      (gh_ms_actual_child_sections Z real zero nw nm sf second sB jw jD).1,cmp⟩
  · intro h i iw
    obtain ⟨j,jw,C,D,hC,hD,cmp⟩ := h i iw
    obtain ⟨C',iC'⟩ := sA.rows i iw
    obtain ⟨D',jD'⟩ := sB.rows j jw
    obtain rfl := (gh_ms_actual_child_sections Z real zero nw nm sf first sA iw iC').2 C hC
    obtain rfl := (gh_ms_actual_child_sections Z real zero nw nm sf second sB jw jD').2 D hD
    exact ⟨j,jw,C,D,iC',jD',cmp⟩


/-- The published actual rank is surjected by the good real codes;
its resulting ordinal alphabet is below the model's Θ. -/
theorem gh_ms_actual_moschovakis_rank_small {w R I n s e V L H B η F θ : M.Domain}
    (th : Theta J R θ) (sub : M.MemberSubset B R)
    (rank : GhMSNormRank Z w R I n s e V L H B η F) : M.mem η θ := by
  obtain ⟨ord,fn,onto,_⟩ := rank
  apply Classical.byContradiction
  intro no
  have incl : M.MemberSubset θ η := by
    rcases KP.ordinal_trichotomy_l K th.1 ord with eq|lt|gt
    · exact eq ▸ fun _ h => h
    · exact ord.transitive.memberSubset lt
    · exact (no gt).elim
  refine gh_no_real_hit Z th (D := F) (fun a at' => ?_) (fun σ a b => (fn0_function_l K fn).1.2 σ a b)
  obtain ⟨σ,σa⟩ := onto a (incl a at')
  exact ⟨σ,sub σ (fn.bound_l σa).1,σa⟩

#print axioms gh_ms_paste_same_stem
#print axioms gh_ms_paste_cons_child
#print axioms gh_ms_star_child_value
#print axioms gh_ms_actual_child_sections
#print axioms gh_ms_star_compare_first_moves_actual
#print axioms gh_ms_actual_moschovakis_rank_small
end UltimateL.Intro.RankMarker
