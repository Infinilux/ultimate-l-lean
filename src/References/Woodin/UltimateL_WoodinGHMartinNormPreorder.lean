import UltimateL_WoodinGHMartinNormDescent
import UltimateL_WoodinGHMartinSecondResponse

/-! Transitivity is obtained by composing two native nonexpansive responses.
Totality follows from the strict delay response given by determinacy on a
failed comparison. Combined with internal minima this yields the exact
prewellorder used in the Moschovakis scale, without postulating any rank. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I E O n σ e A κ V B α β γ : M.Domain}
  (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
  (num : M.IsSetFunctionFromTo J e I w) (clock : GhExactClock Z w E O) (nw : M.mem n w)
  (sf : Fn0_d w w σ) (norm : Fn0_d A κ V)
  (codes : ∀ α, M.mem α B → Fn0_d w w α ∧ GhMSGood (M:=M) w R e A α)

def GhMSResponsive (w R n σ e V α β f : M.Domain) : Prop :=
  Fn0_d R R f ∧
    (∀ i, M.mem i w → ∀ x y x' y', Rd_entry_d x y f → Rd_entry_d x' y' f →
      GhMartinAgree (M:=M) i x x' → GhMartinAgree (M:=M) i y y') ∧
    ∀ x y i j, Rd_entry_d x y f →
      GhMSValue Z w R n σ e α V x i → GhMSValue Z w R n σ e β V y j → M.MemberSubset i j

include real fs num clock nw sf norm codes in
private theorem ms_wins_iff_response (ab : M.mem α B) (bb : M.mem β B) :
    GhMSNormLE Z w R I n σ e α β V E O ↔ ∃ f, GhMSResponsive Z w R n σ e V α β f := by
  obtain ⟨af,ag⟩ := codes α ab
  obtain ⟨bf,bg⟩ := codes β bb
  obtain ⟨h,hf,hr⟩ := gh_martin_comparison_values Z real fs num nw sf norm af ag
  obtain ⟨k,kf,kr⟩ := gh_martin_comparison_values Z real fs num nw sf norm bf bg
  constructor
  · rintro ⟨A₀,S,pay,fn,win⟩
    obtain ⟨f,ff,fr,lip⟩ := gh_martin_second_response_graph Z real fs clock fn
    refine ⟨f,ff,?_,?_⟩
    · intro i iw x y x' y' xy xy' near j ji d
      exact ⟨lip i x x' y y' iw xy xy' (fun p pi a => (near p pi a).mp) j ji d,
        lip i x' x y' y iw xy' xy (fun p pi a => (near p pi a).mpr) j ji d⟩
    · intro x y i j xy xi yj
      obtain ⟨xr,yr,r,rr,rx,ry,rule⟩ := (fr x y).mp xy
      exact Classical.byContradiction fun bad => win r rr rule ((pay r).mpr ⟨rr,
        (gh_martin_norm_loss_iff Z real fs num norm hr kr af bf rx ry
          ((hr x i).mpr ⟨xr,xi⟩) ((kr y j).mpr ⟨yr,yj⟩)).mpr bad⟩)
  · rintro ⟨f,ff,lip,law⟩
    obtain ⟨S,fn,run⟩ := gh_martin_real_response_strategy Z real fs clock ff lip
    obtainₛ P,pay := ⟪r ∈ R | GhMSNormLoss(w,R,n,σ,e,α,β,V,E,O,r)⟫
    refine ⟨P,S,pay,fn,?_⟩
    intro r rr follows rp
    obtain ⟨_,bad⟩ := (pay r).mp rp
    obtain ⟨x,xf,rx⟩ := re_exists_l J Z clock.turns.left.1 ((real.2 r).mp rr)
    obtain ⟨y,yf,ry⟩ := re_exists_l J Z clock.turns.right.1 ((real.2 r).mp rr)
    obtain ⟨i,_,xi⟩ := hf.2.1 x ((real.2 x).mpr xf)
    obtain ⟨j,_,yj⟩ := kf.2.1 y ((real.2 y).mpr yf)
    exact (gh_martin_norm_loss_iff Z real fs num norm hr kr af bf rx ry xi yj).mp bad
      (law x y i j (run r x y rr rx ry follows) ((hr _ _).mp xi).2 ((kr _ _).mp yj).2)

include real fs num clock nw sf norm codes in
theorem gh_martin_norm_trans (ab : M.mem α B) (bb : M.mem β B) (cb : M.mem γ B)
    (u : GhMSNormLE Z w R I n σ e α β V E O) (v : GhMSNormLE Z w R I n σ e β γ V E O) :
    GhMSNormLE Z w R I n σ e α γ V E O := by
  obtain ⟨f,ff,fl,fu⟩ := (ms_wins_iff_response Z real fs num clock nw sf norm codes ab bb).mp u
  obtain ⟨g,gf,gl,gu⟩ := (ms_wins_iff_response Z real fs num clock nw sf norm codes bb cb).mp v
  obtain ⟨k,kf,kr⟩ := gh_martin_comparison_values Z real fs num nw sf norm (codes _ bb).1 (codes _ bb).2
  have ffn := fn0_function_l K ff
  have gfn := fn0_function_l K gf
  obtainₛ F,Ff,Fr := ⟪g ∘ f⟫ via ffn,gfn
  apply (ms_wins_iff_response Z real fs num clock nw sf norm codes ab cb).mpr
  refine ⟨F,fn0_of_function_l K Ff,?_,?_⟩
  · intro i iw x z x' z' xz xz' near
    obtain ⟨_,y,xy,yz⟩ := (Fr x z).mp xz
    obtain ⟨_,y',xy',yz'⟩ := (Fr x' z').mp xz'
    exact gl i iw y z y' z' yz yz' (fl i iw x y x' y' xy xy' near)
  · intro x z i j xz xi zj
    obtain ⟨_,y,xy,yz⟩ := (Fr x z).mp xz
    obtain ⟨p,_,yp⟩ := kf.2.1 y (ff.bound_l xy).2
    have mid := ((kr y p).mp yp).2
    exact fun t ti => gu y z p j yz mid zj t (fu x y i p xy xi mid t ti)

include real fs num clock nw sf norm codes in
theorem gh_martin_norm_total (ad : AD_d J) (ok : M.IsOrdinal κ) (ab : M.mem α B) (bb : M.mem β B) :
    GhMSNormLE Z w R I n σ e α β V E O ∨ GhMSNormLE Z w R I n σ e β α V E O := by
  by_cases h : GhMSNormLE Z w R I n σ e α β V E O
  · exact .inl h
  obtain ⟨af,ag⟩ := codes α ab
  obtain ⟨bf,bg⟩ := codes β bb
  obtain ⟨f,ff,fr⟩ := gh_martin_comparison_values Z real fs num nw sf norm af ag
  obtain ⟨g,gf,gr⟩ := gh_martin_comparison_values Z real fs num nw sf norm bf bg
  obtain ⟨d,slow,strict⟩ := gh_martin_failed_norm_strict Z real fs num clock norm ff gf fr gr ad ok af bf h
  apply Or.inr
  apply (ms_wins_iff_response Z real fs num clock nw sf norm codes bb ab).mpr
  refine ⟨d,fn0_of_function_l K slow.1,?_,?_⟩
  · intro i iw x y x' y' xy xy' near
    obtain ⟨q,si,qw⟩ := real.1.1.2 i iw
    have lift {a b a' b'} (ab' : Rd_entry_d a b d) (ab'' : Rd_entry_d a' b' d)
        (same : Initial (M:=M) i a a') :=
      slow.2 i iw q qw si a (slow.1.input_mem_of_pairMember ab') a' (slow.1.input_mem_of_pairMember ab'')
        b (slow.1.output_mem_of_pairMember ab') b' (slow.1.output_mem_of_pairMember ab'') ab' ab'' same
    intro j ji a
    have jq := (real.1.isOrdinal K).mem qw
    exact ⟨lift xy xy' (fun p pi t => (near p pi t).mp) j (jq.transitive i si.predecessor_mem j ji) a,
      lift xy' xy (fun p pi t => (near p pi t).mpr) j (jq.transitive i si.predecessor_mem j ji) a⟩
  · intro x y i j xy xi yj
    have sy := (fr y j).mpr ⟨slow.1.output_mem_of_pairMember xy,yj⟩
    have sx := (gr x i).mpr ⟨slow.1.input_mem_of_pairMember xy,xi⟩
    exact fun t ti => (ok.mem (ff.bound_l sy).2).transitive i (strict _ _ _ _ xy sy sx) t ti

#print axioms gh_martin_norm_trans
#print axioms gh_martin_norm_total
end UltimateL.Intro.RankMarker
