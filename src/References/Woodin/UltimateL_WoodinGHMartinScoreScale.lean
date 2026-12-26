import UltimateL_WoodinGHMartinScoreThread
import UltimateL_WoodinGHMartinSourceLimit
import UltimateL_WoodinCoordinateScaleClosure

/-! The membership law for the actual Martin--Steel common ordinal score
vectors. The chosen finite comparison moves build the source-real
approximants; only then is the verified source triangle applied. The
tower theorem of Claim 4 uses separate ballot and coherence data. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate MSScoreOutput / msScoreOutput_m (w R e x C L n y) in M using Z :=
  ⟪y ∈ R ∧ ∃ σ, ∃ t ∈ R, ∃ p ∈ R, rd_entry0_sat_l(n,σ,C) ∧ rd_entry0_sat_l(n,t,L) ∧
    GhMSPaste(w,n,x,t,p) ∧ GhMSEval(w,e,σ,p,y)⟫

set_option maxHeartbeats 2700000 in
theorem gh_ms_common_score_limit {w R I e E P W δ J₀ S N G H B η Y X F : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w)
    (good : ∀ σ, M.mem σ B ↔ M.mem σ R ∧ GhMSGood (M:=M) w R e E σ)
    (source : GhMSOriginalSource Z w E P W δ J₀ S N G H)
    (scores : ∀ σ g i a, Rd_entry_d σ g Y →
      (Rd_entry_d i a g ↔ M.mem i w ∧ GhMSCommonCoordinate Z w R I e N X F σ i a))
    (rank : ∀ P Q a b, Rd_entry_d P a F → Rd_entry_d Q b F → (GhMSCompare Z w R P Q ↔ a = b ∨ M.mem a b)) :
    ScaleLimitLaw w η B Y := by
  let hw := real.1
  let ow := hw.isOrdinal K
  have num := enum.1.1
  intro s h A sf hf af diagonal
  refine (good s).mpr ⟨(real.2 s).mpr (fn0_function_l K sf),?_⟩
  intro x xr y yr eval
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  obtain ⟨C,L,z,cf,lf,zero,same,adjacent⟩ := gh_ms_common_score_thread Z real dc idx enum
    (fun σ σB => ((good σ).mp σB).1)
    (fun n nw => by obtain ⟨V,_,nV⟩ := source.table.2.2 n nw; exact ⟨V,nV⟩)
    source.table.1.2 scores rank sf hf af xf diagonal
  have gcf {n σ : M.Domain} (ns : Rd_entry_d n σ C) :
      Fn0_d w w σ ∧ GhMSGood (M:=M) w R e E σ := by
    have a := (good σ).mp (cf.bound_l ns).2
    exact ⟨fn0_of_function_l K ((real.2 σ).mp a.1),a.2⟩
  have realf {t : M.Domain} (tr : M.mem t R) : Fn0_d w w t := fn0_of_function_l K ((real.2 t).mp tr)
  obtainₛ (point) O,ofn,orr := ⟪n ∈ w ↦ v ∈ E | MSScoreOutput(w,R,e,x,C,L,n,v)⟫ using J
  case value =>
    intro n nw
    obtain ⟨σ,_,ns⟩ := cf.2.1 n nw
    obtain ⟨t,tr,nt⟩ := lf.2.2 n nw
    obtain ⟨p,pr,paste⟩ := gh_martin_paste_exists Z real nw xf (realf tr)
    obtain ⟨v,vf,ev⟩ := gh_martin_eval_exists Z hw idx num (gcf ns).1 (realf pr)
    have vr := (real.2 v).mpr (fn0_function_l K vf)
    refine ⟨v,(gcf ns).2 p pr v vr ev,⟨vr,σ,t,tr,p,pr,ns,nt,paste,ev⟩,?_⟩
    rintro v' ⟨v'r,σ',t',t'r,p',p'r,ns',nt',ps',ev'⟩
    have es : σ' = σ := (fn0_function_l K cf).1.2 _ _ _ ns' ns
    subst σ'
    have et : t' = t := lf.1.2 _ _ _ nt' nt
    subst t'
    have ep : p' = p := gh_martin_paste_unique Z (realf p'r) (realf pr) ps' paste
    subst p'
    exact gh_martin_eval_unique Z real idx num (gcf ns).1 (realf pr) vf (realf v'r) ev ev'
  have of := fn0_of_function_l K ofn
  apply gh_ms_source_limit_of_descending Z hw source yf of
  · intro i b ib
    have iw := (yf.bound_l ib).1
    obtain ⟨p,sp,pw⟩ := hw.1.2 i iw
    obtain ⟨k,kw,pk,look⟩ := gh_martin_eval_finite_read Z hw idx num sf xf yf eval pw
    refine ⟨k,kw,?_⟩
    intro n nw kn v nv
    obtain ⟨vR,σ,t,tr,u,ur,ns,nt,paste,ev⟩ := ((orr n v).mp nv).2
    have input : GhAgree (M:=M) k x u := by
      intro j jk a
      have jn := kn j jk
      have jw := ow.transitive n nw j jn
      constructor
      · exact fun jx => (paste j jw a).mpr (.inl ⟨jn,jx⟩)
      · intro ju
        obtain ⟨b,_,jbx⟩ := xf.2.1 j jw
        have jbu := (paste j jw b).mpr (.inl ⟨jn,jbx⟩)
        have eq : b = a := ((real.2 u).mp ur).1.2 _ _ _ jbu ju
        exact eq ▸ jbx
    have vv := realf vR
    exact (look σ u v vv (same n σ k ns kn) input ev i sp.predecessor_mem b).mp ib
  · intro n m V v v' a b nw mw sm nV nv mv va v'b
    obtain ⟨vR,σ,t,tr,u,ur,ns,nt,paste,ev⟩ := ((orr n v).mp nv).2
    obtain ⟨v'R,τ,t',t'r,u',u'r,mt,mt',paste',ev'⟩ := ((orr m v').mp mv).2
    obtain ⟨d,r,nd,rr,cons,next⟩ := adjacent n m σ τ V t' t sm ns mt nV mt' nt
    have parent : GhMSValue Z w R n x e σ V t a := ⟨u,ur,v,vR,paste,ev,va⟩
    have child : GhMSValue Z w R m x e τ V t' b := ⟨u',u'r,v',v'R,paste',ev',v'b⟩
    have ahead := (gh_ms_star_child_value Z real zero nw sm xf xf t'r rr
      (fun _ _ _ => Iff.rfl) nd cons).mpr child
    exact next a b ahead parent

/- Actual common score table and its diagonal membership law, from an
ordinary positive Suslin source and explicit internal AD and DC. -/
set_option maxHeartbeats 1400000 in
theorem gh_ms_actual_score_scale {w R I e E P B θ : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w) (esub : M.MemberSubset E R)
    (good : ∀ σ, M.mem σ B ↔ M.mem σ R ∧ GhMSGood (M:=M) w R e E σ)
    (th : Theta J R θ) (ad : AD_d J) (dc : Dc_d J w)
    (ord : M.IsOrdinal P) (proj : GhOrdinaryProjection Z w P E) :
    ∃ η W Y, M.mem η θ ∧ M.IsOrdinal η ∧ M.IsFunctionSpace J W w η ∧
      Fn0_d B W Y ∧ ScaleLimitLaw w η B Y ∧ ScaleCoordinateLimit w η B Y := by
  obtain ⟨W₀,δ,J₀,S,N,G,H,source⟩ := gh_ms_original_source_of_suslin Z real ord esub proj
  obtain ⟨U,X,F₀,η,F,chart,small,oη,rank,_,law⟩ := gh_ms_common_payoff_rank Z real idx enum.1.1
    ad dc th source.ordinal (fun σ σB => (good σ).mp σB) source.table (fun _ V nV =>
      fn0_of_function_l K ((source.space V).mp (source.table.output_mem_of_pairMember nV)))
  obtain ⟨W,Y,space,yf,scores⟩ := gh_ms_common_score_vectors Z real idx enum source.table chart rank
  have lim : ScaleLimitLaw w η B Y := gh_ms_common_score_limit Z real dc idx enum good source scores law
  refine ⟨η,W,Y,small,oη,space,yf,lim,?_⟩
  exact scale_coordinate_limit_of_diagonal Z real.1
    (fun σ _ _ a b => (fn0_function_l K yf).1.2 σ _ _ a b)
    (fun _ g sg => fn0_of_function_l K ((space g).mp (yf.bound_l sg).2))
    (fun σ σB => by obtain ⟨g,_,sg⟩ := yf.2.1 σ σB; exact ⟨g,sg⟩) lim

#print axioms gh_ms_common_score_limit
#print axioms gh_ms_actual_score_scale
end UltimateL.Intro.RankMarker
