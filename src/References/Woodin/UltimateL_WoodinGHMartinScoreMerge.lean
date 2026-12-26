import UltimateL_WoodinGHMartinCutOrder

/-! The finite score calculation for Claims 1 and 2. The two
embedding conditions below concern individual codes. They mention
neither tests nor strategies winning the comparison games. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e B δ Q H T G P Y σ E O N L U X V W A D F n m a b c s t u v x y z f g h r k i j : M.Domain}

def GhMSVectorLE (n g h : M.Domain) : Prop :=
  ∀ i, M.mem i n → ∀ a b, Rd_entry_d i a g → Rd_entry_d i b h → M.MemberSubset a b

structure GhMSMerge (w B δ Q H T G Y n x v y : M.Domain) : Prop where
  good : M.mem y B → M.mem x B ∧ M.mem v B ∧
    ∀ a b c, Rd_entry_d x a Y → Rd_entry_d v b Y → Rd_entry_d y c Y →
      GhMSVectorLE (M:=M) n a c ∧ GhMSVectorLE (M:=M) n b c
  bad : ¬ M.mem y B →
    (¬ M.mem x B ∧ GhMSBadLE Z w δ Q H T G n x y) ∨
    (¬ M.mem v B ∧ GhMSBadLE Z w δ Q H T G n v y ∧ ¬ GhMSBadLE Z w δ Q H T G n y v)

structure GhMSScoring (w B δ Q H T P Y n : M.Domain) : Prop where
  omega : M.IsOmega w
  length : M.mem n w
  ord : M.IsOrdinal δ
  pair : M.IsCartesianProduct J Q w δ
  graph : ∃ V, Fn0_d B V Y
  typed : ∀ x g, Rd_entry_d x g Y → Fn0_d w P g

variable (sc : GhMSScoring Z w B δ Q H T P Y n)

include sc in
theorem gh_martin_score_decision {X' : M.Domain}
    (merge : GhMSMerge Z w B δ Q H T G Y n x v y)
    (neg : ∀ a, Fn0_d n P a → ¬ M.mem a X → M.mem a X') :
    GhMSScore Z w B δ Q H T G P Y n X x y ∨ GhMSScore Z w B δ Q H T G P Y n X' v y := by
  by_cases good : M.mem y B
  · obtain ⟨xb,vb,up⟩ := merge.good good
    obtain ⟨_,fn⟩ := sc.graph
    obtain ⟨a,_,xa⟩ := fn.2.1 _ xb
    obtain ⟨b,_,vb'⟩ := fn.2.1 _ vb
    obtain ⟨c,_,yc⟩ := fn.2.1 _ good
    obtain ⟨ac,bc⟩ := up a b c xa vb' yc
    have cf := fn0_function_l K (sc.typed _ _ yc)
    obtain ⟨t,tf,cut,_⟩ := ds_prefix_l J Z sc.omega cf sc.length
    have sub := (ds_restrict_iff_l J tf cf.1).mp cut
    have ft := fn0_of_function_l K tf
    by_cases tx : M.mem t X
    · exact .inl (.inr (.inr ⟨xb,good,a,c,xa,yc,ac,t,tx,ft,sub⟩))
    exact .inr (.inr (.inr ⟨vb,good,b,c,vb',yc,bc,t,neg t ft tx,ft,sub⟩))
  rcases merge.bad good with ⟨no,le⟩|⟨no,le,_⟩
  · exact .inl (.inr (.inl ⟨no,good,le⟩))
  · exact .inr (.inr (.inl ⟨no,good,le⟩))

include sc in
theorem gh_martin_score_cycle (zy : GhMSVectorLE (M:=M) n y z)
    (yr : Rd_entry_d r y Y) (zr : Rd_entry_d s z Y)
    (az : GhMSVectorLE (M:=M) n a y) (ya : GhMSVectorLE (M:=M) n z a)
    (uF : Fn0_d n P u) (ua : M.MemberSubset u a) : M.MemberSubset u y := by
  intro p pu
  obtain ⟨i,ii,d,_,pair⟩ := uF.1 p pu
  have iw := sc.omega.transitive K n sc.length i ii
  obtain ⟨e,_,ie⟩ := (sc.typed _ _ yr).2.1 i iw
  obtain ⟨f,_,if'⟩ := (sc.typed _ _ zr).2.1 i iw
  have id' : Rd_entry_d i d a := ⟨p,pair,ua p pu⟩
  have eq := Z.1.eq_of_same_members d e fun l =>
    ⟨az i ii d e id' ie l,fun le => ya i ii f d if' id' l (zy i ii e f ie if' l le)⟩
  obtain ⟨p',pair',mem⟩ := ie
  exact J.unique pair' (eq ▸ pair) ▸ mem

include sc in
set_option maxHeartbeats 2400000 in
theorem gh_martin_score_meet {X' M₀ : M.Domain}
    (inner : GhMSMerge Z w B δ Q H T G Y n x y z)
    (outer : GhMSMerge Z w B δ Q H T G Y n a b y)
    (left : GhMSScore Z w B δ Q H T G P Y n X z a)
    (right : GhMSScore Z w B δ Q H T G P Y n X' z b)
    (meet : ∀ d, M.mem d X → M.mem d X' → M.mem d M₀) :
    GhMSScore Z w B δ Q H T G P Y n M₀ x y := by
  by_cases yb : M.mem y B
  · by_cases zb : M.mem z B
    · obtain ⟨xb,_,up⟩ := inner.good zb
      obtain ⟨_,_,high⟩ := outer.good yb
      obtain ⟨V,fn⟩ := sc.graph
      obtain ⟨g,_,xg⟩ := fn.2.1 _ xb
      obtain ⟨h,_,yh⟩ := fn.2.1 _ yb
      obtain ⟨_,_,l,p,zl,ap,lp,d,dx,df,dp⟩ :=
        (left.resolve_left fun h => h.1 zb).resolve_left fun h => h.1 zb
      obtain ⟨_,_,l',q,zl',bq,lq,e,ex,ef,eq⟩ :=
        (right.resolve_left fun h => h.1 zb).resolve_left fun h => h.1 zb
      obtain rfl := (fn0_function_l K fn).1.2 _ _ _ zl zl'
      obtain ⟨gl,hl⟩ := up _ _ _ xg yh zl
      obtain ⟨ph,qh⟩ := high _ _ _ ap bq yh
      have dh := gh_martin_score_cycle Z sc hl yh zl ph lp df dp
      have eh := gh_martin_score_cycle Z sc hl yh zl qh lq ef eq
      have hf := fn0_function_l K (sc.typed _ _ yh)
      have same : e = d := ((ds_restrict_iff_l J (fn0_function_l K ef) hf.1).mpr eh).eq Z.1
        ((ds_restrict_iff_l J (fn0_function_l K df) hf.1).mpr dh)
      refine .inr (.inr ⟨xb,yb,g,h,xg,yh,?_,d,meet d dx (same ▸ ex),df,dh⟩)
      intro i ii u v iu iv
      have iw := sc.omega.transitive K n sc.length i ii
      obtain ⟨j,_,ij⟩ := (sc.typed _ _ zl).2.1 i iw
      obtain ⟨k,_,ik⟩ := (sc.typed _ _ ap).2.1 i iw
      exact fun l lu => ph i ii k v ik iv l (lp i ii j k ij ik l (gl i ii u j iu ij l lu))
    exact .inl ⟨((inner.bad zb).resolve_right fun h => h.1 yb).1,yb⟩
  have prior {d X₀} (bad : ¬ M.mem d B) (le : GhMSBadLE Z w δ Q H T G n d y)
      (win : GhMSScore Z w B δ Q H T G P Y n X₀ z d) :
      ¬ M.mem z B ∧ GhMSBadLE Z w δ Q H T G n z y := by
    rcases win with h|⟨no,_,step⟩|h
    · exact (bad h.2).elim
    · exact ⟨no,gh_martin_bad_trans Z sc.omega sc.ord sc.pair step le⟩
    · exact (bad h.2.1).elim
  have lower : ¬ M.mem z B ∧ GhMSBadLE Z w δ Q H T G n z y := by
    rcases outer.bad yb with ⟨no,le⟩|⟨no,le,_⟩
    · exact prior no le left
    · exact prior no le right
  obtain ⟨no,le⟩ := (inner.bad lower.1).resolve_right (fun h => h.2.2 lower.2)
  exact .inr (.inl ⟨no,yb,gh_martin_bad_trans Z sc.omega sc.ord sc.pair le lower.2⟩)

#print axioms gh_martin_score_decision
#print axioms gh_martin_score_cycle
#print axioms gh_martin_score_meet
end UltimateL.Intro.RankMarker
