import UltimateL_WoodinGHMartinStemTransport
import UltimateL_WoodinGHDelayedStrategy

/-! The value attached to a real move in the actual G(u;α,β) is
φ_|u|(α*(u⌢x)).  For good codes this is an actual ordinal-valued function
on all of the model's reals. Failure of the II comparison gives a strict,
one-turn delayed response because of AD, not a comparison supplied as data. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I E O n σ e A κ V α β : M.Domain}
  (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
  (num : M.IsSetFunctionFromTo J e I w)
  (clock : GhExactClock Z w E O) (nw : M.mem n w) (sf : Fn0_d w w σ)
  (norm : Fn0_d A κ V)

include real fs num in
theorem gh_martin_eval_unique {c x a b : M.Domain} (cf : Fn0_d w w c) (xf : Fn0_d w w x)
    (af : Fn0_d w w a) (bf : Fn0_d w w b)
    (p : GhMSEval (M:=M) w e c x a) (q : GhMSEval (M:=M) w e c x b) : a=b := by
  apply Fn0_d.ext_l Z.1 af bf
  intro i iw
  obtain ⟨l,sl,lw⟩ := real.1.1.2 i iw
  obtain ⟨s,ss,cut,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K xf) lw
  obtain ⟨j,jw,sj⟩ := num.2.2 s ((fs s).mpr ⟨l,lw,ss⟩)
  obtain ⟨d,_,jd⟩ := cf.2.1 j jw
  have h : GhMSAddress (M:=M) w e x i j :=
    ⟨l,lw,sl,s,fn0_of_function_l K ss,(ds_restrict_iff_l J ss (fn0_function_l K xf).1).mp cut,sj⟩
  exact ⟨d,p i iw j d h jd,q i iw j d h jd⟩

set_predicate GhMSValue / ghMSValue_m (w R n σ e α V x i) in M using Z, J :=
  ⟪∃ p ∈ R, ∃ a ∈ R, GhMSPaste(w,n,σ,x,p) ∧ GhMSEval(w,e,α,p,a) ∧ rd_entry0_sat_l(a,i,V)⟫

include real fs num in
private theorem ms_value_unique {x i j : M.Domain} (cf : Fn0_d w w α) (norm : Fn0_d A κ V)
    (p : GhMSValue Z w R n σ e α V x i) (q : GhMSValue Z w R n σ e α V x j) : i=j := by
  obtain ⟨s,sr,a,ar,hs,ha,ai⟩ := p
  obtain ⟨t,tr,b,br,ht,hb,bj⟩ := q
  obtain rfl := gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 s).mp sr))
    (fn0_of_function_l K ((real.2 t).mp tr)) hs ht
  obtain rfl := gh_martin_eval_unique Z real fs num cf (fn0_of_function_l K ((real.2 s).mp sr))
    (fn0_of_function_l K ((real.2 a).mp ar)) (fn0_of_function_l K ((real.2 b).mp br)) ha hb
  exact (fn0_function_l K norm).1.2 _ _ _ ai bj

include real fs num nw sf norm in
theorem gh_martin_comparison_values (cf : Fn0_d w w α) (good : GhMSGood (M:=M) w R e A α) :
    ∃ h, Fn0_d R κ h ∧ ∀ x i, Rd_entry_d x i h ↔ M.mem x R ∧ GhMSValue Z w R n σ e α V x i := by
  obtainₛ (point) h,hf,hr := ⟪x ∈ R ↦ i ∈ κ | GhMSValue(w,R,n,σ,e,α,V,x,i)⟫ using J
  case value =>
    intro x xr
    obtain ⟨p,pr,px⟩ := gh_martin_paste_exists Z real nw sf (fn0_of_function_l K ((real.2 x).mp xr))
    obtain ⟨a,af,pa⟩ := gh_martin_eval_exists Z real.1 fs num cf (fn0_of_function_l K ((real.2 p).mp pr))
    have ar := (real.2 a).mpr (fn0_function_l K af)
    obtain ⟨i,ik,ai⟩ := norm.2.1 a (good p pr a ar pa)
    have v : GhMSValue Z w R n σ e α V x i := ⟨p,pr,a,ar,px,pa,ai⟩
    exact ⟨i,ik,v,fun j hj => ms_value_unique Z real fs num cf norm v hj⟩
  exact ⟨h,fn0_of_function_l K hf,hr⟩

variable {h k : M.Domain}
  (hf : Fn0_d R κ h) (kf : Fn0_d R κ k)
  (hr : ∀ x i, Rd_entry_d x i h ↔ M.mem x R ∧ GhMSValue Z w R n σ e α V x i)
  (kr : ∀ y j, Rd_entry_d y j k ↔ M.mem y R ∧ GhMSValue Z w R n σ e β V y j)

include real fs num norm hr kr in
theorem gh_martin_norm_loss_iff (af : Fn0_d w w α) (bf : Fn0_d w w β) {r x y i j : M.Domain}
    (rx : Re_d J E r x) (ry : Re_d J O r y) (xi : Rd_entry_d x i h) (yj : Rd_entry_d y j k) :
    GhMSNormLoss Z w R n σ e α β V E O r ↔ ¬ M.MemberSubset i j := by
  obtain ⟨xr,p,pr,a,ar,px,pa,ai⟩ := (hr x i).mp xi
  obtain ⟨yr,q,qr,b,br,qy,qb,bj⟩ := (kr y j).mp yj
  constructor
  · rintro ⟨x',_,y',_,p',pr',q',qr',a',ar',b',br',rr,rr',px',qy',pa',qb',bad⟩
    obtain rfl := re_unique_l J Z.1 rr rx
    obtain rfl := re_unique_l J Z.1 rr' ry
    obtain rfl := gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 p).mp pr))
      (fn0_of_function_l K ((real.2 p').mp pr')) px px'
    obtain rfl := gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 q).mp qr))
      (fn0_of_function_l K ((real.2 q').mp qr')) qy qy'
    obtain rfl := gh_martin_eval_unique Z real fs num af (fn0_of_function_l K ((real.2 p).mp pr))
      (fn0_of_function_l K ((real.2 a).mp ar)) (fn0_of_function_l K ((real.2 a').mp ar')) pa pa'
    obtain rfl := gh_martin_eval_unique Z real fs num bf (fn0_of_function_l K ((real.2 q).mp qr))
      (fn0_of_function_l K ((real.2 b).mp br)) (fn0_of_function_l K ((real.2 b').mp br')) qb qb'
    exact fun le => bad ⟨i,j,ai,bj,le⟩
  · intro bad
    refine ⟨x,xr,y,yr,p,pr,q,qr,a,ar,b,br,rx,ry,px,qy,pa,qb,?_⟩
    rintro ⟨i',j',ai',bj',le⟩
    obtain rfl := (fn0_function_l K norm).1.2 _ _ _ ai ai'
    obtain rfl := (fn0_function_l K norm).1.2 _ _ _ bj bj'
    exact bad le

include real fs num clock norm hf kf hr kr in
theorem gh_martin_failed_norm_strict (ad : AD_d J) (ok : M.IsOrdinal κ) (af : Fn0_d w w α) (bf : Fn0_d w w β)
    (notLE : ¬ GhMSNormLE Z w R I n σ e α β V E O) :
    ∃ f, GhOneDelay Z w R f ∧ ∀ y x i j, Rd_entry_d y x f → Rd_entry_d x i h → Rd_entry_d y j k → M.mem j i := by
  obtainₛ Pay,pay := ⟪r ∈ R | GhMSNormLoss(w,R,n,σ,e,α,β,V,E,O,r)⟫
  rcases (ad_iff_l J Z.1 real fs).mp ad Pay (fun r rp => ((pay r).mp rp).1) with ⟨S,fn,win⟩|⟨S,win⟩
  · obtain ⟨f,_,slow,play⟩ := gh_first_response_one_delay Z real fs clock fn
    refine ⟨f,slow,?_⟩
    intro y x i j yx xi yj
    obtain ⟨r,rr,ry,rx,rule⟩ := play y x yx
    have nle := (gh_martin_norm_loss_iff Z real fs num norm hr kr af bf rx ry xi yj).mp ((pay r).mp (win r rr rule)).2
    rcases ok.compare_eq_l Z.1 (hf.bound_l xi).2 (kf.bound_l yj).2 with rfl|ij|ji
    · exact (nle (fun _ => id)).elim
    · exact (nle (fun x hx => (ok.mem (kf.bound_l yj).2).transitive i ij x hx)).elim
    · exact ji
  · exact (notLE ⟨Pay,S,pay,win⟩).elim

#print axioms gh_martin_comparison_values
#print axioms gh_martin_norm_loss_iff
#print axioms gh_martin_failed_norm_strict
end UltimateL.Intro.RankMarker
