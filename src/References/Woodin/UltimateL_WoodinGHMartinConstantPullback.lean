import UltimateL_WoodinGHMartinActualBallots
import UltimateL_WoodinGHNormalize

/-! The constant-output reduction in Martin--Steel Theorem 1.1.
The good strategy codes compute the original set on a genuinely closed
graph: digit at a nonempty history is the target digit at its last
clock position; the empty history carries an arbitrary fixed zero. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R e I z x c : M.Domain}

set_predicate GhMSConstantDigit / ghMSConstantDigit_m (w e z x j d) in M using Z.1 :=
  ⟪∃ u, ∃ l ∈ w, Fn0_d(l,w,u) ∧ rd_entry0_sat_l(u,j,e) ∧
    ((Formula.satisfies_isEmpty_iff(l) ∧ d = z) ∨
      ∃ k, Formula.satisfies_isSuccessor_iff(l,k) ∧ rd_entry0_sat_l(k,d,x))⟫

def GhMSConstantCode (w e z x c : M.Domain) : Prop :=
  ∀ j, M.mem j w → ∀ d, Rd_entry_d j d c ↔ GhMSConstantDigit (M:=M) w e z x j d

set_predicate GhMSConstantPartial / ghMSConstantPartial_m (w e z s t) in M using Z.1 :=
  ⟪∀ j d, rd_entry0_sat_l(j,d,t) → ∀ u, ∀ l ∈ w, Fn0_d(l,w,u) →
    rd_entry0_sat_l(u,j,e) →
    (Formula.satisfies_isEmpty_iff(l) → d = z) ∧
    ∀ k b, Formula.satisfies_isSuccessor_iff(l,k) → rd_entry0_sat_l(k,b,s) → d = b⟫

variable (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w)

include Z hw enum in
private theorem const_digit_unique (xf : Fn0_d w w x) {j d d' : M.Domain}
    (dj : GhMSConstantDigit (M:=M) w e z x j d)
    (dj' : GhMSConstantDigit (M:=M) w e z x j d') : d=d' := by
  obtain ⟨u,l,lw,uf,uj,ha⟩ := dj
  obtain ⟨v,m,mw,vf,vj,hb⟩ := dj'
  obtain rfl := enum.1.2 u v j uj vj
  obtain rfl := uf.domain_eq_l Z.1 vf
  rcases ha with ⟨e₀,za⟩|⟨k,sk,kd⟩ <;> rcases hb with ⟨e₁,zb⟩|⟨l',sl,ld⟩
  · exact (Z.1.eq_of_same_members _ _ za).trans (Z.1.eq_of_same_members _ _ zb).symm
  · exact (e₀ l' ((sl l').mpr (.inr fun _ => Iff.rfl))).elim
  · exact (e₁ k ((sk k).mpr (.inr fun _ => Iff.rfl))).elim
  · obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 (((hw.isOrdinal K).mem lw).mem ((sk k).mpr (.inr fun _ => Iff.rfl))) sk sl
    exact (fn0_function_l K xf).1.2 _ _ _ kd ld

include Z hw idx enum in
theorem gh_ms_constant_code (zw : M.mem z w) (xf : Fn0_d w w x) :
    ∃ c, Fn0_d w w c ∧ GhMSConstantCode w e z x c := by
  obtainₛ (point) c,cf,read := ⟪j ∈ w ↦ d ∈ w | GhMSConstantDigit(w,e,z,x,j,d)⟫ using J
  case value =>
    intro j jw
    obtain ⟨u,ui,uj⟩ := enum.2 j jw
    obtain ⟨l,lw,uf⟩ := (idx u).mp ui
    have fin := fn0_of_function_l K uf
    have total : ∃ d, M.mem d w ∧ GhMSConstantDigit (M:=M) w e z x j d := by
      by_cases ne : ∃ k, M.mem k l
      · obtain ⟨k,kw,sk⟩ := hw.exists_predecessor_of_mem_of_nonempty Z lw ne
        obtain ⟨d,dw,kd⟩ := xf.2.1 k kw
        exact ⟨d,dw,u,l,lw,fin,uj,.inr ⟨k,sk,kd⟩⟩
      · exact ⟨z,zw,u,l,lw,fin,uj,.inl ⟨fun k kl => ne ⟨k,kl⟩,fun _ => Iff.rfl⟩⟩
    obtain ⟨d,dw,defn⟩ := total
    exact ⟨d,dw,defn,fun d' => const_digit_unique Z hw enum xf defn⟩
  exact ⟨c,fn0_of_function_l K cf,fun j jw d => (read j d).trans (and_iff_right jw)⟩

include Z hw idx enum in
theorem gh_ms_constant_eval {a b : M.Domain} (xf : Fn0_d w w x) (bf : Fn0_d w w b)
    (af : Fn0_d w w a) (constant : GhMSConstantCode w e z x c) (ev : GhMSEval (M:=M) w e c a b) : b=x := by
  apply (fn0_function_l K bf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K xf).1.1
  intro i d
  by_cases iw : M.mem i w
  · obtain ⟨l,s,lw⟩ := hw.1.2 i iw
    obtain ⟨r,rf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K af) lw
    obtain ⟨j,jw,rj⟩ := enum.1.1.2.2 r ((idx r).mpr ⟨l,lw,rf⟩)
    obtain ⟨g,_,ig⟩ := xf.2.1 i iw
    have addr : GhMSAddress (M:=M) w e a i j := ⟨l,lw,s,r,fn0_of_function_l K rf,
      (ds_restrict_iff_l J rf (fn0_function_l K af).1).mp cut,rj⟩
    have jg := (constant j jw g).mpr ⟨r,l,lw,fn0_of_function_l K rf,rj,.inr ⟨i,s,ig⟩⟩
    have iv := ev i iw j g addr jg
    exact ⟨fun id' => (fn0_function_l K bf).1.2 _ _ _ iv id' ▸ ig,
      fun id' => (fn0_function_l K xf).1.2 _ _ _ ig id' ▸ iv⟩
  · exact ⟨fun h => (iw (bf.bound_l h).1).elim,fun h => (iw (xf.bound_l h).1).elim⟩

include Z hw idx enum in
theorem gh_ms_constant_closed_graph :
    ∃ B, ∀ x c, Fn0_d w w x → Fn0_d w w c →
      (GhClosedPair (M:=M) w B x c ↔ GhMSConstantCode w e z x c) := by
  obtainₛ B,_rel,read := ⟪s,t ∈ I | GhMSConstantPartial(w,e,z,s,t)⟫ using J
  refine ⟨B,fun x c xf cf => ⟨?_,?_⟩⟩
  · intro closed j jw d
    have digit : ∀ d, Rd_entry_d j d c → GhMSConstantDigit (M:=M) w e z x j d := by
      intro d jd
      obtain ⟨u,ui,uj⟩ := enum.2 j jw
      obtain ⟨l,lw,uf⟩ := (idx u).mp ui
      have fin := fn0_of_function_l K uf
      have fromGuard {m : M.Domain} (mw : M.mem m w) (jm : M.mem j m) :
          ∃ s, M.IsSetFunctionFromTo J s m w ∧ M.IsRestrictionOf J s x m ∧
            ((∀ k, ¬ M.mem k l) → d=z) ∧ ∀ k b, M.SuccessorOf l k → Rd_entry_d k b s → d=b := by
        obtain ⟨s,sf,sx,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) mw
        obtain ⟨t,tf,tc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K cf) mw
        have st := closed m s t mw (fn0_of_function_l K sf)
          ((ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sx) (fn0_of_function_l K tf)
          ((ds_restrict_iff_l J tf (fn0_function_l K cf).1).mp tc)
        obtain ⟨ez,ef⟩ := ((read s t).mp st).2.2 j d ((tc.2 j d).mpr ⟨jm,jd⟩) u l lw fin uj
        exact ⟨s,sf,sx,fun emp => Z.1.eq_of_same_members _ _ (ez emp),
          fun k b sk kb => Z.1.eq_of_same_members _ _ (ef k b sk kb)⟩
      by_cases ne : ∃ k, M.mem k l
      · obtain ⟨k,kw,sk⟩ := hw.exists_predecessor_of_mem_of_nonempty Z lw ne
        obtain ⟨j',sj,jw'⟩ := hw.1.2 j jw
        obtain ⟨k',sk',kw'⟩ := hw.1.2 k kw
        obtain ⟨m,mw,jm,km⟩ := gh_max_nat Z (hw.isOrdinal K) jw' kw'
        obtain ⟨s,_,sx,_,use⟩ := fromGuard mw (jm _ ((sj j).mpr (.inr fun _ => Iff.rfl)))
        obtain ⟨b,_,kb⟩ := xf.2.1 k kw
        have db := use k b sk ((sx.2 k b).mpr ⟨km _ ((sk' k).mpr (.inr fun _ => Iff.rfl)),kb⟩)
        exact ⟨u,l,lw,fin,uj,.inr ⟨k,sk,db.symm ▸ kb⟩⟩
      · obtain ⟨m,sm,mw⟩ := hw.1.2 j jw
        obtain ⟨_,_,_,use,_⟩ := fromGuard mw ((sm j).mpr (.inr fun _ => Iff.rfl))
        have emp : (∀ k, ¬ M.mem k l) := fun k kl => ne ⟨k,kl⟩
        exact ⟨u,l,lw,fin,uj,.inl ⟨emp,fun q => (use emp : d=z) ▸ Iff.rfl⟩⟩
    refine ⟨digit d,fun dd => ?_⟩
    obtain ⟨a,_,ja⟩ := cf.2.1 j jw
    exact const_digit_unique Z hw enum xf (digit a ja) dd ▸ ja
  · intro constant n s t nw sf sx tf tc
    apply (read s t).mpr
    refine ⟨(idx s).mpr ⟨n,nw,fn0_function_l K sf⟩,(idx t).mpr ⟨n,nw,fn0_function_l K tf⟩,?_⟩
    intro j d jd u l lw uf uj
    have jw := hw.transitive K n nw _ (tf.bound_l jd).1
    obtain ⟨p,pjd,pt⟩ := jd
    have dd := (constant j jw d).mp ⟨p,pjd,tc p pt⟩
    constructor
    · intro empty
      have eq := const_digit_unique Z hw enum xf dd ⟨u,l,lw,uf,uj,.inl ⟨empty,fun _ => Iff.rfl⟩⟩
      exact fun p => (eq : d=z) ▸ Iff.rfl
    · rintro k b sk ⟨q,qkb,qs⟩
      have eq := const_digit_unique Z hw enum xf dd ⟨u,l,lw,uf,uj,.inr ⟨k,sk,⟨q,qkb,sx q qs⟩⟩⟩
      exact fun p => (eq : d=b) ▸ Iff.rfl

include Z idx enum in
/-- A raw homogeneous representation of the good Martin strategy codes
gives a raw homogeneous representation of the original set, and hence a
presentation. This final closed pullback adds no norm or routing premise. -/
theorem gh_ms_constant_pullback {C E θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sub : M.MemberSubset E R) (raw : GhRawHom Z w θ C)
    (good : ∀ c, M.mem c C ↔ M.mem c R ∧ GhMSGood (M:=M) w R e E c) :
    GhPresented Z w R θ E ∧ GhRawHom Z w θ E := by
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨B,closed⟩ := gh_ms_constant_closed_graph Z (z:=z) real.1 idx enum
  refine gh_plain_project Z real ad dc th raw sub (J₀:=B) ?_
  intro x xf
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  constructor
  · intro xe
    obtain ⟨c,cf,cx⟩ := gh_ms_constant_code Z real.1 idx enum zw xf
    refine ⟨c,cf,(closed x c xf cf).mpr cx,(good c).mpr ⟨(real.2 c).mpr (fn0_function_l K cf),?_⟩⟩
    intro a ar b br ev
    exact (gh_ms_constant_eval Z real.1 idx enum xf (fn0_of_function_l K ((real.2 b).mp br)) (fn0_of_function_l K ((real.2 a).mp ar)) cx ev).symm ▸ xe
  · rintro ⟨c,cf,cl,cb⟩
    obtain ⟨b,bf,ev⟩ := gh_martin_eval_exists Z real.1 idx enum.1.1 cf xf
    have be := (good c).mp cb |>.2 x xr b ((real.2 b).mpr (fn0_function_l K bf)) ev
    exact gh_ms_constant_eval Z real.1 idx enum xf bf xf ((closed x c xf cf).mp cl) ev ▸ be

#print axioms gh_ms_constant_code
#print axioms gh_ms_constant_eval
#print axioms gh_ms_constant_closed_graph
#print axioms gh_ms_constant_pullback
end UltimateL.Intro.RankMarker
