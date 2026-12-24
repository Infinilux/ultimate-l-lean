import UBScaleLimitInequality
import UBScaleLexOrdinal
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate LeastRight / leastRight_m (w Λ Y F T x h) in M using Z, Z.1, I :=
  ⟪∃ b, GhChartLeftmost(w,Y,F,T,x,b) ∧ Formula.satisfies_isRightFunctionProjection_iff(h,b,w,Λ)⟫

set_predicate EventuallyRight / eventuallyRight_m (w Λ Y F T A k v) in M using Z, Z.1, I :=
  ⟪∃ m ∈ w, ∀ i ∈ w, ¬ (i ∈ m) → ∀ y g,
    rd_entry0_sat_l(i,y,A) → LeastRight(w,Λ,Y,F,T,y,g) → rd_entry0_sat_l(k,v,g)⟫

include Z in
theorem least_right_exists {w Λ Y F T x : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ)
    (pair : M.IsCartesianProduct I Y w Λ) (fs : Fseq_space_d I w Y F)
    (hit : Tp_projection_d I w w Y F T x) :
    ∃ g, LeastRight Z w Λ Y F T x g := by
  obtain ⟨b,least⟩ := gh_chart_leftmost_exists Z hw oΛ pair fs hit
  obtain ⟨g,rg⟩ := tp_right_l I Z pair least.1.1
  exact ⟨g,b,least,rg⟩

include Z in
theorem least_right_fn {w Λ Y F T x g : M.Domain} (right : LeastRight Z w Λ Y F T x g) :
    Fn0_d w Λ g := right.elim (fun _ h=>fn0_of_function_l K h.2.1)

include Z in
private theorem common_later {w m n : M.Domain}
    (hw : M.IsOmega w) (mw : M.mem m w) (nw : M.mem n w) :
    ∃ i, M.mem i w ∧ ¬ M.mem i m ∧ ¬ M.mem i n := by
  rcases (hw.isOrdinal K).compare_eq_l Z.1 mw nw with eq | lt | gt
  · subst n
    exact ⟨m,mw,KP.mem_irrefl_d K m,KP.mem_irrefl_d K m⟩
  · exact ⟨n,nw,fun h=>KP.mem_irrefl_d K n (((hw.isOrdinal K).mem nw).transitive m lt n h),
      KP.mem_irrefl_d K n⟩
  · exact ⟨m,mw,KP.mem_irrefl_d K m,
      fun h=>KP.mem_irrefl_d K m (((hw.isOrdinal K).mem mw).transitive n gt m h)⟩

set_option maxHeartbeats 3500000 in
include Z in
/-- For an actual convergent sequence of domain reals with eventually
constant each finite-prefix rank, construct the limiting label vector
inside the object model and obtain the full norm lower-limit inequality.
Here prefix stability is expressed by the equivalent exact equality of
the ordinal-collapse ranks (literal prefix equality, read by LexOrdinal). -/
theorem actual_stable_prefix_limit {w Λ Y F T B A x : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ)
    (pair : M.IsCartesianProduct I Y w Λ) (fs : Fseq_space_d I w Y F)
    (readB : ∀ y, M.mem y B → Tp_projection_d I w w Y F T y)
    (seq : Fn0_d w B A) (fx : Fn0_d w w x)
    (conv : ∀ n, M.mem n w → ∃ m, M.mem m w ∧ ∀ i, M.mem i w → ¬ M.mem i m →
      ∀ y, Rd_entry_d i y A → PrefixAgreement n w x y)
    (stable : ∀ n, M.mem n w → ∃ m, M.mem m w ∧
      ∀ i, M.mem i w → ¬ M.mem i m → ∀ j, M.mem j w → ¬ M.mem j m →
        ∀ y z g h, Rd_entry_d i y A → Rd_entry_d j z A →
          LeastRight Z w Λ Y F T y g → LeastRight Z w Λ Y F T z h → PrefixAgreement n Λ g h) :
    ∃ h, Fn0_d w Λ h ∧ (∀ k v, Rd_entry_d k v h → EventuallyRight Z w Λ Y F T A k v) ∧
      ∃ p f, GhChartLeftmost Z w Y F T x p ∧ M.IsRightFunctionProjection I f p w Λ ∧
        ∀ n, M.mem n w → LexPrefixLE n Λ f h := by
  have leastOf i (iw : M.mem i w) : ∃ y g, Rd_entry_d i y A ∧ LeastRight Z w Λ Y F T y g := by
    obtain ⟨y,yB,iy⟩ := seq.2.1 i iw
    obtain ⟨g,gg⟩ := least_right_exists Z hw oΛ pair fs (readB y yB)
    exact ⟨y,g,iy,gg⟩
  have existsDigit k (kw : M.mem k w) : ∃ v, M.mem v Λ ∧ EventuallyRight Z w Λ Y F T A k v := by
    obtain ⟨n,kn,nw⟩ := hw.1.2 k kw
    obtain ⟨m,mw,st⟩ := stable n nw
    obtain ⟨y,g,my,lg⟩ := leastOf m mw
    obtain ⟨v,vΛ,kv⟩ := (least_right_fn Z lg).2.1 k kw
    exact ⟨v,vΛ,m,mw,fun i iw in' z f iz lf=>
      st m mw (KP.mem_irrefl_d K m) i iw in' y z g f my iz lg lf k kn.predecessor_mem v vΛ kv⟩
  have digitUnique k v v' (hv : EventuallyRight Z w Λ Y F T A k v)
      (hv' : EventuallyRight Z w Λ Y F T A k v') : v=v' := by
    obtain ⟨m,mw,hv⟩ := hv
    obtain ⟨m',mw',hv'⟩ := hv'
    obtain ⟨i,iw,im,im'⟩ := common_later Z hw mw mw'
    obtain ⟨y,g,iy,lg⟩ := leastOf i iw
    exact (fn0_function_l K (least_right_fn Z lg)).1.2 k v v' (hv i iw im y g iy lg) (hv' i iw im' y g iy lg)
  obtainₛ (point) h,hf,read := ⟪k ∈ w ↦ v ∈ Λ | EventuallyRight(w,Λ,Y,F,T,A,k,v)⟫ using I
  case bound =>
    trace_state
    intro k v kw hv
    obtain ⟨a,aΛ,ha⟩ := existsDigit k kw
    exact digitUnique k a v ha hv ▸ aΛ
  have diag n (nw : M.mem n w) : ∃ y b g, GhChartLeftmost Z w Y F T y b ∧
      M.IsRightFunctionProjection I g b w Λ ∧ ∀ k, M.mem k n → ∀ a v,
        Rd_entry_d k a x → Rd_entry_d k v h → Rd_entry_d k a y ∧ Rd_entry_d k v g := by
    obtain ⟨m,mw,cv⟩ := conv n nw
    obtain ⟨m',mw',st⟩ := stable n nw
    obtain ⟨i,iw,im,im'⟩ := common_later Z hw mw mw'
    obtain ⟨y,g,iy,lg⟩ := leastOf i iw
    obtain ⟨b,bl,bg⟩ := lg
    refine ⟨y,b,g,bl,bg,fun k kn a v ka kv=>⟨?_,?_⟩⟩
    · exact cv i iw im y iy k kn a (fx.bound_l ka).2 ka
    · obtain ⟨m'',mw'',ev⟩ := ((read k v).mp kv).2
      obtain ⟨j,jw,jm',jm''⟩ := common_later Z hw mw' mw''
      obtain ⟨z,f,jz,lf⟩ := leastOf j jw
      exact st j jw jm' i iw im' z y f g jz iy lf ⟨b,bl,bg⟩
        k kn v (hf.output_mem_of_pairMember kv) (ev j jw jm'' z f jz lf)
  exact ⟨h,fn0_of_function_l K hf,fun k v kv=>((read k v).mp kv).2,
    least_prefix_limit_law Z hw oΛ pair fs fx (fn0_of_function_l K hf) diag⟩
#print axioms actual_stable_prefix_limit
end UltimateL.HODSeat.UBScaleSource
