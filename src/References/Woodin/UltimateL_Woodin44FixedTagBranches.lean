import UltimateL_Woodin44FixedTagTower
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! The bounded two-channel tree reads the old paired word at every
internally finite length. In particular, spurious full branches cannot
be produced by changing the delay witnesses at successive lengths. -/
namespace UltimateL.Woodin44.TaggedSource
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

theorem push_digit {Q p q i d a : M.Domain} (h : AtDigit (M:=M) Q p i d a)
    (sub : M.MemberSubset p q) : AtDigit (M:=M) Q q i d a :=
  ⟨h.choose,h.choose_spec.1,
    h.choose_spec.2.1.imp fun k ⟨kp,km⟩ => ⟨kp,sub k km⟩,h.choose_spec.2.2⟩

include Z in
theorem digit_unique {X Q p i d a u b : M.Domain}
    (fp : Fn0_d X Q p) (h : AtDigit (M:=M) Q p i d a) (h' : AtDigit (M:=M) Q p i u b) :
    d=u ∧ a=b := by
  obtain ⟨l,_,il,da⟩ := h
  obtain ⟨r,_,ir,ub⟩ := h'
  obtain rfl := (fn0_function_l K fp).1.2 i l r il ir
  exact kpair_injective_l M da ub

theorem digit_total {X w κ Q p i : M.Domain} (pair : M.IsCartesianProduct I Q w κ)
    (fp : Fn0_d X Q p) (ix : M.mem i X) :
    ∃ d, M.mem d w ∧ ∃ a, M.mem a κ ∧ AtDigit (M:=M) Q p i d a := by
  obtain ⟨l,lq,il⟩ := fp.2.1 i ix
  obtain ⟨d,dw,a,ak,da⟩ := (pair l).mp lq
  exact ⟨d,dw,a,ak,l,lq,il,da⟩

/-- For the decoded old word q, take the real digit from i and the
ordinal label from c(i) in the complete tagged word p. -/
def PullsClock (w _κ Q c p q : M.Domain) : Prop :=
  ∀ i j d' a' d a, M.mem i w → Rd_entry_d i j c →
    AtDigit (M:=M) Q p i d a' → AtDigit (M:=M) Q p j d' a → AtDigit (M:=M) Q q i d a

set_predicate PullPoint / pullPoint_m (w κ Q c p i l) in M :=
  ⟪∃ j ∈ w, rd_entry0_sat_l(i,j,c) ∧ ∃ d ∈ w, ∃ d' ∈ w, ∃ a ∈ κ, ∃ a' ∈ κ,
    AtDigit(Q,p,i,d,a') ∧ AtDigit(Q,p,j,d',a) ∧ kpair0_sat_l(l,d,a)⟫

theorem tagged_branch_decoded_word {w κ Q c p : M.Domain}
    (pair : M.IsCartesianProduct I Q w κ) (clock : Fn0_d w w c) (fp : Fn0_d w Q p) :
    ∃ q, Fn0_d w Q q ∧ PullsClock (M:=M) w κ Q c p q := by
  obtainₛ (point) q,fq,read := ⟪i ∈ w ↦ l ∈ Q | PullPoint(w,κ,Q,c,p,i,l)⟫ using I
  case value =>
    intro i iw
    obtain ⟨j,jw,ij⟩ := clock.2.1 i iw
    obtain ⟨d,dw,a',aw,ia⟩ := digit_total Z pair fp iw
    obtain ⟨d',dw',a,ak,ja⟩ := digit_total Z pair fp jw
    obtain ⟨l,la⟩ := I.total d a
    refine ⟨l,(pair l).mpr ⟨d,dw,a,ak,la⟩,⟨j,jw,ij,d,dw,d',dw',a,ak,a',aw,ia,ja,la⟩,?_⟩
    rintro l' ⟨j',_,ij',v,_,v',_,h,_,h',_,vi,ji,lh⟩
    obtain rfl := (fn0_function_l K clock).1.2 i j' j ij' ij
    obtain ⟨rfl,_⟩ := digit_unique Z fp vi ia
    obtain ⟨_,rfl⟩ := digit_unique Z fp ji ja
    exact (I.unique lh la).symm
  refine ⟨q,fn0_of_function_l K fq,?_⟩
  intro i j d' a' d a iw ij di dj
  obtain ⟨l,da⟩ := I.total d a
  have di0 := di
  have dj0 := dj
  obtain ⟨l₁,lq,_,de⟩ := di0
  obtain ⟨l₂,lp,_,db⟩ := dj0
  obtain ⟨d₁,dw,a₁,ak₁,da₁⟩ := (pair l₁).mp lq
  obtain ⟨d₂,dw₂,a₂,ak₂,da₂⟩ := (pair l₂).mp lp
  obtain ⟨eqd,eqa'⟩ := kpair_injective_l M da₁ de
  obtain ⟨eqd',eqa⟩ := kpair_injective_l M da₂ db
  have dw0 : M.mem d w := eqd ▸ dw
  have dw20 : M.mem d' w := eqd' ▸ dw₂
  have ak20 : M.mem a κ := eqa ▸ ak₂
  have ak10 : M.mem a' κ := eqa' ▸ ak₁
  exact ⟨l,(pair l).mpr ⟨d,dw0,a,ak20,da⟩,(read i l).mpr
    ⟨iw,j,(clock.bound_l ij).2,ij,d,dw0,d',dw20,a,ak20,a',ak10,di,dj,da⟩,da⟩

def ClockWindow (w b c : M.Domain) : Prop :=
  ∀ k, M.mem k w → ∃ m, M.mem m w ∧ M.mem b m ∧
    ∀ i, M.mem i k → M.mem i m ∧ ∃ j, M.mem j m ∧ Rd_entry_d i j c

include Z in
theorem prefix_digit {w m Q p s i d a : M.Domain} (_fp : Fn0_d w Q p)
    (rs : M.IsRestrictionOf I s p m) (im : M.mem i m) (h : AtDigit (M:=M) Q p i d a) :
    AtDigit (M:=M) Q s i d a :=
  h.imp fun l ⟨lq,il,pr⟩ => ⟨lq,(rs.2 i l).mpr ⟨im,il⟩,pr⟩

/-- Every branch having tag z decodes to the H channel; with tag o it
decodes to the E channel. Both signs assert membership in the actual
old tree at every internally finite level. -/
theorem tagged_branch_sound {w κ Q G b z o c H E T p q t d : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct I Q w κ)
    (space : Fseq_space_d I w Q G) (mt : TaggedTree (M:=M) w κ Q G b z o c H E T)
    (ne : z≠o)
    (fp : Fn0_d w Q p) (fq : Fn0_d w Q q) (clk : ClockWindow (M:=M) w b c)
    (mark : AtDigit (M:=M) Q p b d t) (path : Branch_d G T p)
    (decode : PullsClock (M:=M) w κ Q c p q) :
    (t=z ∧ Branch_d G H q) ∨ (t=o ∧ Branch_d G E q) := by
  have mark0 := mark
  obtain ⟨l,lq,_,ldt⟩ := mark0
  obtain ⟨v,dw0,h,tk0,pr⟩ := (pair l).mp lq
  obtain ⟨eqd,eqt⟩ := kpair_injective_l M pr ldt
  have dw : M.mem d w := eqd ▸ dw0
  have tk : M.mem t κ := eqt ▸ tk0
  have atLevel (k : M.Domain) (kw : M.mem k w) :
      ∃ r, M.IsSetFunctionFromTo I r k Q ∧ M.IsRestrictionOf I r q k ∧
        ((t=z ∧ M.mem r H) ∨ (t=o ∧ M.mem r E)) := by
    obtain ⟨m,mw,bm,cover⟩ := clk k kw
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l I Z hw (fn0_function_l K fp) mw
    have sub := (ds_restrict_iff_l I sf (fn0_function_l K fp).1).mp cut
    have sg := (space s).mpr ⟨m,mw,sf⟩
    obtain ⟨_,m',mw',fn,cases⟩ := (mt s).mp (path s sg sub)
    have eq := (fn0_function_l K fn).2.1.eq Z.1 sf.2.1
    subst m'
    have mtag := prefix_digit Z fp cut bm mark
    obtain ⟨r,rf,rc,_⟩ := ds_prefix_l I Z hw (fn0_function_l K fq) kw
    have work (tag old) (lane : OldLane (M:=M) w κ Q b z tag c old m s) :
        t=tag ∧ M.mem r old := by
      have tv := Z.1.eq_of_same_members t tag ((lane.1 b bm d dw t tk mtag).2 (fun _ => Iff.rfl))
      obtain ⟨r',ro,ff,read⟩ := lane.2 k kw cover
      have eqr : r'=r := ff.ext_l Z.1 (fn0_of_function_l K rf) (by
        intro i ik
        obtain ⟨im,j,jm,ij⟩ := cover i ik
        obtain ⟨x,xw,v,vk,vi⟩ := digit_total Z pair (fn0_of_function_l K sf) im
        obtain ⟨x',x'w,h',h'k,hj⟩ := digit_total Z pair (fn0_of_function_l K sf) jm
        have vd := read i ik j jm ij x xw h' h'k x' x'w v vk vi hj
        have vq := decode i j x' v x h' ((hw.isOrdinal K).transitive k kw i ik) ij (push_digit vi sub) (push_digit hj sub)
        obtain ⟨l,_,il,lp⟩ := vd
        obtain ⟨l',_,iv,l'p⟩ := prefix_digit Z fq rc ik vq
        obtain rfl := I.unique lp l'p
        exact ⟨l,il,iv⟩)
      exact ⟨tv,eqr ▸ ro⟩
    exact ⟨r,rf,rc,cases.imp (work z H) (work o E)⟩
  obtain ⟨k,empty,kw⟩ := hw.1.1
  obtain ⟨_,_,_,cases⟩ := atLevel k kw
  rcases cases with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · refine .inl ⟨rfl,(tree_branch_l I Z hw space (fn0_function_l K fq)).mpr ?_⟩
    intro m mw
    obtain ⟨r,_,rc,h⟩ := atLevel m mw
    exact ⟨r,h.elim And.right (fun h' => (ne h'.1).elim),rc⟩
  · refine .inr ⟨rfl,(tree_branch_l I Z hw space (fn0_function_l K fq)).mpr ?_⟩
    intro m mw
    obtain ⟨r,_,rc,h⟩ := atLevel m mw
    exact ⟨r,h.elim (fun h' => (ne h'.1.symm).elim) And.right,rc⟩

#print axioms tagged_branch_decoded_word
#print axioms tagged_branch_sound
end UltimateL.Woodin44.TaggedSource
