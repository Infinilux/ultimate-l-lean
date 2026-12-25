import UltimateL_Woodin44FixedTagClock
import UltimateL_WoodinHCChartLeastStep

/-! Actual construction of complete delayed branches; exact ordinary
projection and literal least-tag test. No choice of independent
witnesses at increasing finite stages is made. -/
namespace UltimateL.Woodin44.TaggedSource
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate TagLabel / tagLabel_m (w κ Q b pad tag c q j a) in M :=
  ⟪a ∈ κ ∧ ((j ∈ b ∧ (∀ v,v ∈ a ↔ v ∈ pad)) ∨
    ((∀ v,v ∈ j ↔ v ∈ b) ∧ (∀ v,v ∈ a ↔ v ∈ tag)) ∨
      ∃ i ∈ w, rd_entry0_sat_l(i,j,c) ∧ ∃ d ∈ w, AtDigit(Q,q,i,d,a))⟫

include Z in
private theorem tag_label_unique {w κ Q b pad tag c q j a a' : M.Domain}
    (hw : M.IsOmega w) (bw : M.mem b w)
    (cc : TagClock w b c) (qf : Fn0_d w Q q)
    (la : TagLabel w κ Q b pad tag c q j a)
    (lb : TagLabel w κ Q b pad tag c q j a') : a=a' := by
  have ow := hw.isOrdinal K
  have bo := ow.mem bw
  have before i (jb : M.mem j b) (ij : Rd_entry_d i j c) : False := by
    exact KP.mem_irrefl_d K b (bo.transitive j jb b (cc.2.2.1 i j ij))
  have notself {i} (ij : Rd_entry_d i j c) (eq : j=b) : False :=
    KP.mem_irrefl_d K b (eq ▸ cc.2.2.1 i j ij)
  rcases la.2 with ⟨jb,aa⟩|⟨jb,aa⟩|⟨i,iw,ij,d,dw,qa⟩
  · rcases lb.2 with ⟨_,bb⟩|⟨eq,bb⟩|⟨i,_,ij,_,_,_⟩
    · exact (Z.1.eq_of_same_members a pad aa).trans (Z.1.eq_of_same_members a' pad bb).symm
    · exact (KP.mem_irrefl_d K b ((Z.1.eq_of_same_members j b eq) ▸ jb)).elim
    · exact (before i jb ij).elim
  · have eq := Z.1.eq_of_same_members j b jb
    rcases lb.2 with ⟨jlt,bb⟩|⟨_,bb⟩|⟨i,_,ij,_,_,_⟩
    · exact (KP.mem_irrefl_d K b (eq ▸ jlt)).elim
    · exact (Z.1.eq_of_same_members a tag aa).trans (Z.1.eq_of_same_members a' tag bb).symm
    · exact (notself ij eq).elim
  · rcases lb.2 with ⟨jb,bb⟩|⟨eq,bb⟩|⟨i',i'w,i'j,d',d'w,qb⟩
    · exact (before i jb ij).elim
    · exact (notself ij (Z.1.eq_of_same_members j b eq)).elim
    · obtain rfl := cc.2.2.2.2 i i' j ij i'j
      exact (digit_unique Z qf qa qb).2

include Z in
private theorem tag_label_exists {w κ Q b pad tag c q j : M.Domain}
    (hw : M.IsOmega w) (bw : M.mem b w) (jw : M.mem j w)
    (pair : M.IsCartesianProduct I Q w κ) (padκ : M.mem pad κ) (tagκ : M.mem tag κ)
    (cc : TagClock w b c) (qf : Fn0_d w Q q) :
    ∃ a, TagLabel w κ Q b pad tag c q j a := by
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem jw) ((hw.isOrdinal K).mem bw) with eq|lt|gt
  · exact ⟨tag,tagκ,.inr (.inl ⟨fun v => eq ▸ Iff.rfl,fun _ => Iff.rfl⟩)⟩
  · exact ⟨pad,padκ,.inl ⟨lt,fun _ => Iff.rfl⟩⟩
  · obtain ⟨i,iw,ij⟩ := cc.2.2.2.1 j jw gt
    obtain ⟨d,dw,a,aκ,qa⟩ := digit_total Z pair qf iw
    exact ⟨a,aκ,.inr (.inr ⟨i,iw,ij,d,dw,qa⟩)⟩

set_predicate TagPoint / tagPoint_m (w κ Q b pad tag c q x j l) in M :=
  ⟪∃ d ∈ w, ∃ a ∈ κ, rd_entry0_sat_l(j,d,x) ∧
    TagLabel(w,κ,Q,b,pad,tag,c,q,j,a) ∧ kpair0_sat_l(l,d,a)⟫

include Z in
theorem actual_tagged_word {w κ Q b pad tag c q x : M.Domain}
    (hw : M.IsOmega w) (bw : M.mem b w)
    (pair : M.IsCartesianProduct I Q w κ) (padκ : M.mem pad κ) (tagκ : M.mem tag κ)
    (cc : TagClock w b c) (qf : Fn0_d w Q q) (xf : Fn0_d w w x) :
    ∃ p, M.IsSetFunctionFromTo I p w Q ∧
      ∀ j d a, AtDigit (M:=M) Q p j d a ↔
        Rd_entry_d j d x ∧ TagLabel w κ Q b pad tag c q j a := by
  obtainₛ (point) p,pf,rd := ⟪j ∈ w ↦ l ∈ Q | TagPoint(w,κ,Q,b,pad,tag,c,q,x,j,l)⟫ using I
  case value =>
    intro j jw
    obtain ⟨d,dw,jd⟩ := xf.2.1 j jw
    obtain ⟨a,hl⟩ := tag_label_exists Z hw bw jw pair padκ tagκ cc qf
    obtain ⟨l,lp⟩ := I.total d a
    refine ⟨l,(pair l).mpr ⟨d,dw,a,hl.1,lp⟩,⟨d,dw,a,hl.1,jd,hl,lp⟩,?_⟩
    rintro l' ⟨d',_,a',_,jd',la',lp'⟩
    obtain rfl := (fn0_function_l K xf).1.2 j d' d jd' jd
    obtain rfl := tag_label_unique Z hw bw cc qf la' hl
    exact (I.unique lp' lp).symm
  refine ⟨p,pf,fun j d a => ⟨?_,?_⟩⟩
  · rintro ⟨l,lQ,jl,lp⟩
    obtain ⟨_,v,vw,h,hκ,jv,lh,lv⟩ := (rd j l).mp jl
    obtain ⟨rfl,rfl⟩ := I.injective lv lp
    exact ⟨jv,lh⟩
  · rintro ⟨jd,hl⟩
    obtain ⟨l,lp⟩ := I.total d a
    have dw := (xf.bound_l jd).2
    exact ⟨l,(pair l).mpr ⟨d,dw,a,hl.1,lp⟩,(rd j l).mpr
      ⟨(xf.bound_l jd).1,d,dw,a,hl.1,jd,hl,lp⟩,lp⟩

include Z in
theorem tag_digit_extract {w κ Q b pad tag c q x p : M.Domain}
    (hw : M.IsOmega w) (bw : M.mem b w)
    (cc : TagClock w b c)
    (ql : M.IsLeftFunctionProjection I x q w w)
    (rule : ∀ j d a, AtDigit (M:=M) Q p j d a ↔
        Rd_entry_d j d x ∧ TagLabel w κ Q b pad tag c q j a)
    {i j d a' d' a : M.Domain} (ij : Rd_entry_d i j c)
    (di : AtDigit (M:=M) Q p i d a') (dj : AtDigit (M:=M) Q p j d' a) :
    AtDigit (M:=M) Q q i d a := by
  have xd := ((rule i d a').mp di).1
  obtain ⟨_,la⟩ := (rule j d' a).mp dj
  rcases la.2 with ⟨jb,_⟩|⟨eq,_⟩|⟨k,_,kj,v,_,qa⟩
  · have bj := cc.2.2.1 i j ij
    exact (KP.mem_irrefl_d K b (((hw.isOrdinal K).mem bw).transitive j jb b bj)).elim
  · exact (KP.mem_irrefl_d K b ((Z.1.eq_of_same_members j b eq) ▸ cc.2.2.1 i j ij)).elim
  · have ki := cc.2.2.2.2 k i j kj ij
    subst k
    have xv := (ql.2 i v).mpr ⟨qa.choose,a,qa.choose_spec.2.1,qa.choose_spec.2.2⟩
    obtain rfl := ql.1.1.2 i d v xd xv
    exact qa

include Z in
/-- A genuine old branch in either channel determines a single genuine
new branch. Every old prefix tested by the bounded OldLane read is
taken from that old branch, never chosen independently at each stage. -/
theorem actual_tagged_branch_from_lane {w κ Q G b z o c H E T U t q x : M.Domain}
    (hw : M.IsOmega w) (bw : M.mem b w)
    (pair : M.IsCartesianProduct I Q w κ) (space : Fseq_space_d I w Q G)
    (zκ : M.mem z κ) (tκ : M.mem t κ) (cc : TagClock w b c)
    (tagged : TaggedTree (M:=M) w κ Q G b z o c H E T)
    (channel : (t=z ∧ U=H) ∨ (t=o ∧ U=E))
    (old : GhChartBranch Z w Q G U x q) :
    ∃ p, GhChartBranch Z w Q G T x p ∧
      (∀ i d a, M.mem i w → AtDigit (M:=M) Q p i d a →
        (M.mem i b → a=z) ∧ (i=b → a=t)) := by
  obtain ⟨qf,path,ql⟩ := old
  have qfn := fn0_of_function_l K qf
  have xf := fn0_of_function_l K ql.1
  obtain ⟨p,pf,rule⟩ := actual_tagged_word Z hw bw pair zκ tκ cc qfn xf
  have tags i d a (_iw : M.mem i w) (di : AtDigit (M:=M) Q p i d a) :
      (M.mem i b → a=z) ∧ (i=b → a=t) := by
    obtain ⟨_,la⟩ := (rule i d a).mp di
    refine ⟨fun ib => tag_label_unique Z hw bw cc qfn la ⟨zκ,.inl ⟨ib,fun _ => Iff.rfl⟩⟩,?_⟩
    intro eq
    exact tag_label_unique Z hw bw cc qfn la ⟨tκ,.inr (.inl ⟨fun _ => eq ▸ Iff.rfl,fun _ => Iff.rfl⟩)⟩
  have pl : M.IsLeftFunctionProjection I x p w w := by
    refine ⟨ql.1,fun i d => ⟨?_,?_⟩⟩
    · intro id
      obtain ⟨a,la⟩ := tag_label_exists Z hw bw (xf.bound_l id).1 pair zκ tκ cc qfn
      obtain ⟨l,_,il,ld⟩ := (rule i d a).mpr ⟨id,la⟩
      exact ⟨l,a,il,ld⟩
    · rintro ⟨l,a,il,ld⟩
      exact ((rule i d a).mp ⟨l,pf.output_mem_of_pairMember il,il,ld⟩).1
  have ppath : Branch_d G T p := by
    apply (tree_branch_l I Z hw space pf).mpr
    intro m mw
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l I Z hw pf mw
    have sp := (ds_restrict_iff_l I sf pf.1).mp sc
    have lane : OldLane (M:=M) w κ Q b z t c U m s := by
      refine ⟨?_,?_⟩
      · intro i im d _ a _ di
        obtain ⟨az,at'⟩ := tags i d a ((hw.isOrdinal K).transitive m mw i im) (push_digit di sp)
        exact ⟨fun ib => fun _ => az ib ▸ Iff.rfl,
          fun eq => fun _ => at' (Z.1.eq_of_same_members i b eq) ▸ Iff.rfl⟩
      · intro k kw cover
        obtain ⟨r,rf,rc,_⟩ := ds_prefix_l I Z hw qf kw
        refine ⟨r,path r ((space r).mpr ⟨k,kw,rf⟩) ((ds_restrict_iff_l I rf qf.1).mp rc),
          fn0_of_function_l K rf,?_⟩
        intro i ik j jm ij d dw a aκ d' d'w a' a'κ di dj
        have aq := tag_digit_extract Z hw bw cc ql rule ij (push_digit di sp) (push_digit dj sp)
        exact prefix_digit Z qfn rc ik aq
    have sg := (space s).mpr ⟨m,mw,sf⟩
    refine ⟨s,(tagged s).mpr ⟨sg,m,mw,fn0_of_function_l K sf,?_⟩,sc⟩
    rcases channel with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
    · subst t U
      exact .inl lane
    · subst t U
      exact .inr lane
  exact ⟨p,⟨pf,ppath,pl⟩,tags⟩

include Z in
/-- Exact first coordinate of the decoded old paired word. -/
theorem tagged_decoded_left_projection {w κ Q c x p q : M.Domain}
    (pair : M.IsCartesianProduct I Q w κ) (cf : Fn0_d w w c)
    (pf : Fn0_d w Q p) (qf : Fn0_d w Q q)
    (pl : M.IsLeftFunctionProjection I x p w w)
    (decode : PullsClock (M:=M) w κ Q c p q) :
    M.IsLeftFunctionProjection I x q w w := by
  refine ⟨pl.1,fun i d => ⟨?_,?_⟩⟩
  · intro id
    have iw := pl.1.input_mem_of_pairMember id
    obtain ⟨j,jw,ij⟩ := cf.2.1 i iw
    obtain ⟨v,vw,a',aκ,di⟩ := digit_total Z pair pf iw
    obtain ⟨v',v'w,a,aκ',dj⟩ := digit_total Z pair pf jw
    have iv := (pl.2 i v).mpr ⟨di.choose,a',di.choose_spec.2.1,di.choose_spec.2.2⟩
    have eq := pl.1.1.2 i v d iv id
    obtain ⟨l,_,il,ld⟩ := decode i j v' a' v a iw ij di dj
    exact ⟨l,a,il,eq ▸ ld⟩
  · rintro ⟨l,a,il,ld⟩
    have iw := (qf.bound_l il).1
    obtain ⟨j,jw,ij⟩ := cf.2.1 i iw
    obtain ⟨v,_,a',_,di⟩ := digit_total Z pair pf iw
    obtain ⟨v',_,u,_,dj⟩ := digit_total Z pair pf jw
    have vq := decode i j v' a' v u iw ij di dj
    have eq := (digit_unique Z qf vq ⟨l,(qf.bound_l il).2,il,ld⟩).1
    exact eq ▸ (pl.2 i v).mpr ⟨di.choose,a',di.choose_spec.2.1,di.choose_spec.2.2⟩

include Z in
theorem actual_tagged_branch_to_lane {w κ Q G b z o c H E T x p : M.Domain}
    (hw : M.IsOmega w) (bw : M.mem b w)
    (pair : M.IsCartesianProduct I Q w κ) (space : Fseq_space_d I w Q G)
    (ne : z≠o) (cc : TagClock w b c)
    (tagged : TaggedTree (M:=M) w κ Q G b z o c H E T)
    (path : GhChartBranch Z w Q G T x p) :
    ∃ d t q, AtDigit (M:=M) Q p b d t ∧
      ((t=z ∧ GhChartBranch Z w Q G H x q) ∨ (t=o ∧ GhChartBranch Z w Q G E x q)) := by
  obtain ⟨pf,path,pl⟩ := path
  have pfn := fn0_of_function_l K pf
  obtain ⟨d,_,t,_,mark⟩ := digit_total Z pair pfn bw
  obtain ⟨q,qf,decode⟩ := tagged_branch_decoded_word Z pair cc.1 pfn
  have ql := tagged_decoded_left_projection Z pair cc.1 pfn qf pl decode
  have cases := tagged_branch_sound Z hw pair space tagged ne pfn qf cc.2.1 mark path decode
  exact ⟨d,t,q,mark,cases.imp (fun ⟨eq,h⟩ => ⟨eq,fn0_function_l K qf,h,ql⟩)
    (fun ⟨eq,h⟩ => ⟨eq,fn0_function_l K qf,h,ql⟩)⟩

include Z in
theorem actual_tagged_projection {w κ Q G b z o c H E T x : M.Domain}
    (hw : M.IsOmega w) (bw : M.mem b w)
    (pair : M.IsCartesianProduct I Q w κ) (space : Fseq_space_d I w Q G)
    (zκ : M.mem z κ) (oκ : M.mem o κ) (ne : z≠o) (cc : TagClock w b c)
    (tagged : TaggedTree (M:=M) w κ Q G b z o c H E T) :
    Tp_projection_d I w w Q G T x ↔
      Tp_projection_d I w w Q G H x ∨ Tp_projection_d I w w Q G E x := by
  constructor
  · rintro ⟨p,pf,path,pl⟩
    obtain ⟨_,_,q,_,cases⟩ := actual_tagged_branch_to_lane Z hw bw pair space ne cc tagged ⟨pf,path,pl⟩
    exact cases.imp (fun h => ⟨q,h.2⟩) (fun h => ⟨q,h.2⟩)
  · rintro (⟨q,qf,path,ql⟩|⟨q,qf,path,ql⟩)
    · obtain ⟨p,pb,_⟩ := actual_tagged_branch_from_lane Z hw bw pair space zκ zκ cc tagged
        (.inl ⟨rfl,rfl⟩) ⟨qf,path,ql⟩
      exact ⟨p,pb⟩
    · obtain ⟨p,pb,_⟩ := actual_tagged_branch_from_lane Z hw bw pair space zκ oκ cc tagged
        (.inr ⟨rfl,rfl⟩) ⟨qf,path,ql⟩
      exact ⟨p,pb⟩

include Z in
/-- Every genuine branch, not merely the constructed representative,
has the fixed padding below the actual tag. -/
theorem actual_tagged_branch_padding {w κ Q G b z o c H E T x p i d a : M.Domain}
    (hw : M.IsOmega w) (bw : M.mem b w)
    (pair : M.IsCartesianProduct I Q w κ) (space : Fseq_space_d I w Q G)
    (tagged : TaggedTree (M:=M) w κ Q G b z o c H E T)
    (path : GhChartBranch Z w Q G T x p)
    (ib : M.mem i b) (di : AtDigit (M:=M) Q p i d a) : a=z := by
  have iw := (hw.isOrdinal K).transitive b bw i ib
  obtain ⟨m,im,mw⟩ := hw.1.2 i iw
  obtain ⟨s,sf,sc,_⟩ := ds_prefix_l I Z hw path.1 mw
  have sp := (ds_restrict_iff_l I sf path.1.1).mp sc
  obtain ⟨_,m',_,fn,cases⟩ := (tagged s).mp
    (path.2.1 s ((space s).mpr ⟨m,mw,sf⟩) sp)
  have eq := (fn0_function_l K fn).2.1.eq Z.1 sf.2.1
  subst m'
  have ds := prefix_digit Z (fn0_of_function_l K path.1) sc im.predecessor_mem di
  obtain ⟨l,lQ,_,lp⟩ := di
  obtain ⟨v,vw,u,uκ,vu⟩ := (pair l).mp lQ
  obtain ⟨ed,ea⟩ := I.injective vu lp
  have dw : M.mem d w := ed ▸ vw
  have aκ : M.mem a κ := ea ▸ uκ
  exact Z.1.eq_of_same_members a z
    (cases.elim (fun lane => (lane.1 i im.predecessor_mem d dw a aκ ds).1 ib)
      (fun lane => (lane.1 i im.predecessor_mem d dw a aκ ds).1 ib))

include Z in
/-- The real lex-leftmost branch chooses the first tag exactly on the
projection of the first source lane. In particular this statement
does not merely exhibit some correctly tagged branch. -/
theorem actual_tagged_leftmost_mark {w κ Q G b z o c H E T x p : M.Domain}
    (hw : M.IsOmega w) (bw : M.mem b w)
    (pair : M.IsCartesianProduct I Q w κ) (space : Fseq_space_d I w Q G)
    (zκ : M.mem z κ) (zo : M.mem z o) (ne : z≠o) (cc : TagClock w b c)
    (tagged : TaggedTree (M:=M) w κ Q G b z o c H E T)
    (left : GhChartLeftmost Z w Q G T x p) :
    ∃ d t, AtDigit (M:=M) Q p b d t ∧
      (t=z ∨ t=o) ∧ (t=z ↔ Tp_projection_d I w w Q G H x) := by
  obtain ⟨d,t,q,mark,cases⟩ := actual_tagged_branch_to_lane Z hw bw pair space ne cc tagged left.1
  refine ⟨d,t,mark,cases.imp And.left And.left,⟨?_,?_⟩⟩
  · intro tz
    exact cases.elim (fun h => ⟨q,h.2⟩) (fun h => (ne (tz.symm.trans h.1)).elim)
  · intro hit
    rcases cases with ⟨tz,_⟩|⟨to',_⟩
    · exact tz
    · exfalso
      subst t
      obtain ⟨q',qf,path,ql⟩ := hit
      obtain ⟨p',branch,tags⟩ := actual_tagged_branch_from_lane Z hw bw pair space zκ zκ cc tagged
        (.inl ⟨rfl,rfl⟩) ⟨qf,path,ql⟩
      have past k (kb : M.mem k b) u (ku : Rd_entry_d k u p) : Rd_entry_d k u p' := by
        have kw := (hw.isOrdinal K).transitive b bw k kb
        obtain ⟨v,vw,a,aκ,ua⟩ := (pair u).mp (left.1.1.output_mem_of_pairMember ku)
        have az := actual_tagged_branch_padding Z hw bw pair space tagged left.1 kb
          ⟨u,left.1.1.output_mem_of_pairMember ku,ku,ua⟩
        obtain ⟨v',_,a',_,di⟩ := digit_total Z pair (fn0_of_function_l K branch.1) kw
        have az' := (tags k v' a' kw di).1 kb
        have xv := (left.1.2.2.2 k v).mpr ⟨u,a,ku,ua⟩
        have xv' := (branch.2.2.2 k v').mpr ⟨di.choose,a',di.choose_spec.2.1,di.choose_spec.2.2⟩
        have vv := left.1.2.2.1.1.2 k v v' xv xv'
        have eq := I.unique ua (by rw [vv,az,←az']; exact di.choose_spec.2.2)
        exact eq.symm ▸ di.choose_spec.2.1
      obtain ⟨d',_,a',_,di⟩ := digit_total Z pair (fn0_of_function_l K branch.1) bw
      have az' := (tags b d' a' bw di).2 rfl
      obtain ⟨u,uQ,bu,ud⟩ := mark
      obtain ⟨v,vQ,bv,vd⟩ := di
      have xd := (left.1.2.2.2 b d).mpr ⟨u,o,bu,ud⟩
      have xd' := (branch.2.2.2 b d').mpr ⟨v,a',bv,vd⟩
      have eq := left.1.2.2.1.1.2 b d d' xd xd'
      exact left.2 b bw d u o bu ud p' branch past v z bv (by rw [eq,←az']; exact vd) zo

#print axioms actual_tagged_leftmost_mark
#print axioms actual_tagged_projection
#print axioms actual_tagged_branch_padding
#print axioms actual_tagged_branch_from_lane
#print axioms actual_tagged_word
#print axioms tag_digit_extract
end UltimateL.Woodin44.TaggedSource
