import UltimateL_WoodinGHMartinBinaryAmalgam
import UltimateL_WoodinGHMartinMonotoneNumbering
import UltimateL_WoodinGHMartinBallotRuns
import UltimateL_WoodinGHMartinNestedExit

/-! Convert word embeddings over the fixed finite neighbourhood into
the actual digit lanes used by the Martin--Steel games. The address
arithmetic is internal and the right lane is strictly delayed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMSDigitRoute / ghMSDigitRoute_m (n e F j i) in M using J :=
  ⟪∃ s t a b, ordAdd(a,n,j) ∧ ordAdd(b,n,i) ∧
    rd_entry0_sat_l(s,a,e) ∧ rd_entry0_sat_l(t,b,e) ∧ rd_entry0_sat_l(s,t,F)⟫

private theorem ms_address_tail {w n a : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (aw : M.mem a w) (out : ¬ M.mem a n) :
    ∃ i, M.mem i w ∧ M.IsOrdinalAddition J a n i := by
  let ow := hw.isOrdinal K
  rcases ow.compare_eq_l Z.1 nw aw with eq | lt | gt
  · subst a
    obtain ⟨z,empty,zw⟩ := hw.1.1
    exact ⟨z,zw,(ZF.ordinalAddition_zero_iff Z J empty).mpr rfl⟩
  · obtain ⟨i,add,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z J (ow.mem nw) (ow.mem aw) lt
    have io : M.IsOrdinal i := add.elim fun _ h => h.1.1.1
    have iw := (ZF.ordinalAddition_right_eq_or_mem Z J (ow.mem nw) io add).elim
      (fun eq => eq.symm ▸ aw) (fun ia => ow.transitive a aw i ia)
    exact ⟨i,iw,add⟩
  · exact (out gt).elim

private theorem ms_address_not_early {w n a i : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (iw : M.mem i w)
    (add : M.IsOrdinalAddition J a n i) : ¬ M.mem a n := by
  rcases ZF.ordinalAddition_left_eq_or_mem Z J ((hw.isOrdinal K).mem iw) add with eq | lt
  · exact fun h => KP.mem_irrefl_d K n (eq.symm ▸ h)
  · exact fun h => KP.mem_irrefl_d K n (((hw.isOrdinal K).mem nw).transitive a h n lt)

set_option maxHeartbeats 1700000 in
private theorem ms_numeric_lane {w I e n U F : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (enum : M.IsSetBijectionFromTo J e I w)
    (tail : ∀ s, M.mem s U ↔ M.mem s I ∧ ∃ a, Rd_entry_d s a e ∧ ¬ M.mem a n)
    (ff : M.IsSetInjectionFromTo J F U U) :
    ∃ L, M.IsSetInjectionFromTo J L w w ∧ ∀ j i, Rd_entry_d j i L ↔
      M.mem j w ∧ M.mem i w ∧ GhMSDigitRoute Z n e F j i := by
  let ow := hw.isOrdinal K
  have cancel {a j i : M.Domain} (jw : M.mem j w) (iw : M.mem i w)
      (aj : M.IsOrdinalAddition J a n j) (ai : M.IsOrdinalAddition J a n i) : j = i :=
    ZF.ordinalAddition_right_injective Z J (ow.mem nw) (ow.mem jw) (ow.mem iw) aj ai
  have outward {a b i : M.Domain} (iw : M.mem i w) (ai : M.IsOrdinalAddition J a n i)
      (bi : M.IsOrdinalAddition J b n i) : a = b := by
    obtain ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique Z J n (ow.mem iw)
    exact (u a ai).trans (u b bi).symm
  obtainₛ L,lf,lr := ⟪j ∈ w ↦ i ∈ w | i ∈ w ∧ GhMSDigitRoute(n,e,F,j,i)⟫ using J
  case total =>
    intro j jw
    obtain ⟨a,aj,_⟩ := ZF.ordinalAddition_existsUnique Z J n (ow.mem jw)
    have aw := ZF.ordinalAddition_mem_omega Z J hw nw jw aj
    obtain ⟨s,si,sa⟩ := enum.2 a aw
    have su := (tail s).mpr ⟨si,a,sa,ms_address_not_early Z hw nw jw aj⟩
    obtain ⟨t,tu,st⟩ := ff.1.2.2 s su
    obtain ⟨_,b,tb,out⟩ := (tail t).mp tu
    obtain ⟨i,iw,bi⟩ := ms_address_tail Z hw nw (enum.1.1.output_mem_of_pairMember tb) out
    exact ⟨i,iw,s,t,a,b,aj,bi,sa,tb,st⟩
  case unique =>
    rintro j jw i i' ⟨iw,s,t,a,b,aj,bi,sa,tb,st⟩ ⟨i'w,s',t',a',b',a'j,b'i',s'a',t'b',s't'⟩
    have ea : a'=a := outward jw a'j aj
    have es : s'=s := enum.1.2 _ _ _ (ea ▸ s'a') sa
    subst s'
    have et : t'=t := ff.1.1.2 _ _ _ s't' st
    subst t'
    have eb : b'=b := enum.1.1.1.2 _ _ _ t'b' tb
    exact cancel iw i'w bi (eb ▸ b'i')
  refine ⟨L,⟨lf,?_⟩,lr⟩
  intro j k i ji ki
  obtain ⟨jw,iw,s,t,a,b,aj,bi,sa,tb,st⟩ := (lr j i).mp ji
  obtain ⟨kw,_,s',t',a',b',a'k,b'i,s'a',t'b',s't'⟩ := (lr k i).mp ki
  have eb : b'=b := outward iw b'i bi
  have et : t'=t := enum.1.2 _ _ _ (eb ▸ t'b') tb
  subst t'
  have es : s'=s := ff.2 _ _ _ s't' st
  subst s'
  have ea : a'=a := enum.1.1.1.2 _ _ _ s'a' sa
  exact cancel jw kw aj (ea ▸ a'k)

set_option maxHeartbeats 1800000 in
theorem gh_ms_numeric_lanes {w I e n U F G : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (enum : M.IsSetBijectionFromTo J e I w)
    (tail : ∀ s, M.mem s U ↔ M.mem s I ∧ ∃ a, Rd_entry_d s a e ∧ ¬ M.mem a n)
    (lf : M.IsSetInjectionFromTo J F U U) (rf : M.IsSetInjectionFromTo J G U U)
    (disj : ∀ s u t, Rd_entry_d s t F → ¬ Rd_entry_d u t G)
    (cover : ∀ t, M.mem t U → ∃ s, M.mem s U ∧ (Rd_entry_d s t F ∨ Rd_entry_d s t G))
    (le : ∀ s t a b, Rd_entry_d s t F → Rd_entry_d s a e → Rd_entry_d t b e → a=b ∨ M.mem a b)
    (lt : ∀ s t a b, Rd_entry_d s t G → Rd_entry_d s a e → Rd_entry_d t b e → M.mem a b) :
    ∃ L H, GhMSLanes Z w L H ∧
      (∀ j i, Rd_entry_d j i L ↔ M.mem j w ∧ M.mem i w ∧ GhMSDigitRoute Z n e F j i) ∧
      (∀ j i, Rd_entry_d j i H ↔ M.mem j w ∧ M.mem i w ∧ GhMSDigitRoute Z n e G j i) := by
  let ow := hw.isOrdinal K
  obtain ⟨L,li,lr⟩ := ms_numeric_lane Z hw nw enum tail lf
  obtain ⟨H,hi,hr⟩ := ms_numeric_lane Z hw nw enum tail rf
  refine ⟨L,H,⟨li,hi,?_,?_,?_,?_⟩,lr,hr⟩
  · intro j k i ji ki
    obtain ⟨_,iw,s,t,a,b,_,bi,_,tb,st⟩ := (lr j i).mp ji
    obtain ⟨_,_,s',t',a',b',_,b'i,_,t'b',s't'⟩ := (hr k i).mp ki
    obtain ⟨_,_,same⟩ := ZF.ordinalAddition_existsUnique Z J n (ow.mem iw)
    have eb : b' = b := (same b' b'i).trans (same b bi).symm
    have et : t' = t := enum.1.2 _ _ _ (eb ▸ t'b') tb
    exact disj s s' t st (et ▸ s't')
  · intro i iw
    obtain ⟨b,bi,_⟩ := ZF.ordinalAddition_existsUnique Z J n (ow.mem iw)
    have bw := ZF.ordinalAddition_mem_omega Z J hw nw iw bi
    obtain ⟨t,ti,tb⟩ := enum.2 b bw
    have tu := (tail t).mpr ⟨ti,b,tb,ms_address_not_early Z hw nw iw bi⟩
    obtain ⟨s,su,st⟩ := cover t tu
    obtain ⟨_,a,sa,out⟩ := (tail s).mp su
    obtain ⟨j,jw,aj⟩ := ms_address_tail Z hw nw (enum.1.1.output_mem_of_pairMember sa) out
    exact ⟨j,st.imp (fun st => (lr j i).mpr ⟨jw,iw,s,t,a,b,aj,bi,sa,tb,st⟩)
      (fun st => (hr j i).mpr ⟨jw,iw,s,t,a,b,aj,bi,sa,tb,st⟩)⟩
  · intro j i ji
    obtain ⟨jw,iw,s,t,a,b,aj,bi,sa,tb,st⟩ := (lr j i).mp ji
    rcases le s t a b st sa tb with eq | ab
    · have e : j=i := ZF.ordinalAddition_right_injective Z J (ow.mem nw) (ow.mem jw) (ow.mem iw)
        aj (eq.symm ▸ bi)
      exact e ▸ fun _ => id
    · exact (ow.mem iw).transitive.memberSubset
        ((ZF.ordinalAddition_values_mem_iff Z J (ow.mem nw) (ow.mem jw) (ow.mem iw) aj bi).mp ab)
  · intro j i ji
    obtain ⟨jw,iw,s,t,a,b,aj,bi,sa,tb,st⟩ := (hr j i).mp ji
    exact (ZF.ordinalAddition_values_mem_iff Z J (ow.mem nw) (ow.mem jw) (ow.mem iw) aj bi).mp (lt s t a b st sa tb)


/-- All diagrams in this record use the same numbering, finite cylinder,
word maps, real embeddings and tail-digit maps. No condition about
winning a ballot or comparing ordinal scores is built into the data. -/
structure GhMSActualRoutes
    (w R I e n D U V F o o' z g h L H A B : M.Domain) : Prop where
  finite : Finite_d J w D
  words : ∀ s, M.mem s D → ∃ l, M.mem l w ∧ Fn0_d l w s
  root : ∀ o s, (∀ b, ¬ M.mem b o) → Fn0_d o w s → M.mem s D
  domain : ∀ s, M.mem s D ↔ M.mem s I ∧ ∃ i, M.mem i n ∧ Rd_entry_d s i e
  outside : ∀ s, M.mem s U ↔ M.mem s I ∧ ¬ M.mem s D
  closed : ∀ p l u, M.mem p D → M.mem l w → Fn0_d l w u → M.MemberSubset u p → M.mem u D
  left : M.IsSetInjectionFromTo J g R R
  right : M.IsSetInjectionFromTo J h R R
  tab : Fn0_d D V F
  rows : ∀ s c, Rd_entry_d s c F → GhMartinRouteRow (M:=M) w D s c
  left_route : ∀ p q, Rd_entry_d p q g → GhMartinTransport (M:=M) w D F o p q
  right_route : ∀ p q, Rd_entry_d p q h → GhMartinTransport (M:=M) w D F o' p q
  right_strict : ∃ i, M.mem i o'
  real_cover : ∀ q, M.mem q R → ∃ p, M.mem p R ∧ (Rd_entry_d p q g ∨ Rd_entry_d p q h)
  z_mem : M.mem z w
  word_left : M.IsSetInjectionFromTo J L U U
  word_right : M.IsSetInjectionFromTo J H U U
  word_left_read : ∀ s t, Rd_entry_d s t L ↔ M.mem s U ∧ GhMSWordRoute Z w R z g s t
  word_right_read : ∀ s t, Rd_entry_d s t H ↔ M.mem s U ∧ GhMSWordRoute Z w R z h s t
  word_disjoint : ∀ s u t, Rd_entry_d s t L → ¬ Rd_entry_d u t H
  word_cover : ∀ t, M.mem t U → ∃ s, M.mem s U ∧ (Rd_entry_d s t L ∨ Rd_entry_d s t H)
  lanes : GhMSLanes Z w A B
  digits_left : ∀ j i, Rd_entry_d j i A ↔ M.mem j w ∧ M.mem i w ∧ GhMSDigitRoute Z n e L j i
  digits_right : ∀ j i, Rd_entry_d j i B ↔ M.mem j w ∧ M.mem i w ∧ GhMSDigitRoute Z n e H j i

set_option maxHeartbeats 1700000 in
theorem gh_ms_actual_routing {w R I e n : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w) (mono : GhMSNumberMonotone (M:=M) w e)
    (nw : M.mem n w) (pos : ∃ i, M.mem i n) :
    ∃ D U V F o o' z g h L H A B, GhMSActualRoutes Z w R I e n D U V F o o' z g h L H A B := by
  let hw := real.1
  let ow := hw.isOrdinal K
  obtain ⟨z,zero,zw⟩ := hw.1.1
  have zn : M.mem z n := by
    rcases ow.compare_eq_l Z.1 zw nw with eq | lt | gt
    · exact (pos.elim fun i in' => zero i (eq.symm ▸ in')).elim
    · exact lt
    · exact (zero n gt).elim
  obtain ⟨D,fin,domain,words⟩ := gh_martin_numbered_domain Z nw idx enum.1
  have root : ∀ o s, (∀ b, ¬ M.mem b o) → Fn0_d o w s → M.mem s D := by
    intro o s empty sf
    have oz := Z.1.eq_of_same_members o z fun i => iff_of_false (empty i) (zero i)
    have ow' : M.mem o w := oz.symm ▸ zw
    have si := (idx s).mpr ⟨o,ow',fn0_function_l K sf⟩
    obtain ⟨a,_,sa⟩ := enum.1.1.2.2 s si
    obtain ⟨t,ti,tz⟩ := enum.2 z zw
    obtain ⟨l,lw,tf⟩ := (idx t).mp ti
    have c := mono o l s t a z sf (fn0_of_function_l K tf)
      (fun i io => (empty i io).elim) (fun i _ _ io _ _ => (empty i io).elim) sa tz
    exact (domain s).mpr ⟨si,a,c.elim (fun e => e.symm ▸ zn) (fun a'z => (zero a a'z).elim),sa⟩
  have closed : ∀ p l u, M.mem p D → M.mem l w → Fn0_d l w u → M.MemberSubset u p → M.mem u D := by
    intro p l u pd lw uf up
    obtain ⟨pi,b,bn,pb⟩ := (domain p).mp pd
    obtain ⟨m,mw,pf⟩ := (idx p).mp pi
    have ui := (idx u).mpr ⟨l,lw,fn0_function_l K uf⟩
    obtain ⟨a,_,ua⟩ := enum.1.1.2.2 u ui
    have lm : M.MemberSubset l m := by
      intro i il
      obtain ⟨d,_,id'⟩ := uf.2.1 i il
      obtain ⟨t,pt,tu⟩ := id'
      exact pf.input_mem_of_pairMember ⟨t,pt,up t tu⟩
    have c := mono l m u p a b uf (fn0_of_function_l K pf) lm (by
      intro i a' b' _ ia ib
      obtain ⟨t,pt,tu⟩ := ia
      exact .inl (pf.1.2 _ _ _ ⟨t,pt,up t tu⟩ ib)) ua pb
    exact (domain u).mpr ⟨ui,a,c.elim (fun e => e.symm ▸ bn)
      (fun ab => (ow.mem nw).transitive b bn a ab),ua⟩
  obtainₛ U,outside := ⟪s ∈ I | s ∉ D⟫
  have tail s : M.mem s U ↔ M.mem s I ∧ ∃ a, Rd_entry_d s a e ∧ ¬ M.mem a n := by
    refine (outside s).trans (and_congr_right fun si => ⟨?_,?_⟩)
    · intro no
      obtain ⟨a,_,sa⟩ := enum.1.1.2.2 s si
      exact ⟨a,sa,fun an => no ((domain s).mpr ⟨si,a,an,sa⟩)⟩
    · rintro ⟨a,sa,no⟩ sd
      obtain ⟨_,b,bn,sb⟩ := (domain s).mp sd
      exact no (enum.1.1.1.2 _ _ _ sb sa ▸ bn)
  obtain ⟨V,F,o,o',g,h,tab,rows,_,strict,gf,hf,gr,hr,disj,cover⟩ :=
    gh_martin_real_partition Z hw fin words root real
  have leftRoute p q (pq : Rd_entry_d p q g) := ((gr p q).mp pq).2.2
  have rightRoute p q (pq : Rd_entry_d p q h) := ((hr p q).mp pq).2.2
  obtain ⟨L,H,lf,hf',lr,hr',d,c⟩ := gh_martin_finite_word_lanes Z real idx closed zw outside
    gf hf leftRoute rightRoute disj cover
  have le s t a b (st : Rd_entry_d s t L) (sa : Rd_entry_d s a e) (tb : Rd_entry_d t b e) :
      a=b ∨ M.mem a b := by
    obtain ⟨su,st'⟩ := (lr s t).mp st
    obtain ⟨k,_,sf,tf,edge,_⟩ := gh_martin_word_route_safe Z real rows leftRoute ((outside s).mp su).2 st'
    exact mono k k s t a b sf tf (fun _ => id) (fun i p q _ ip iq => edge i p q ip iq) sa tb
  have lt s t a b (st : Rd_entry_d s t H) (sa : Rd_entry_d s a e) (tb : Rd_entry_d t b e) :
      M.mem a b := by
    obtain ⟨su,st'⟩ := (hr' s t).mp st
    obtain ⟨k,_,sf,tf,edge,ne⟩ := gh_martin_word_route_safe Z real rows rightRoute ((outside s).mp su).2 st'
    rcases mono k k s t a b sf tf (fun _ => id) (fun i p q _ ip iq => edge i p q ip iq) sa tb with eq | lt
    · exact (ne strict (enum.1.2 _ _ _ sa (eq.symm ▸ tb))).elim
    · exact lt
  obtain ⟨A,B,lanes,al,br⟩ := gh_ms_numeric_lanes Z hw nw enum tail lf hf' d c le lt
  exact ⟨D,U,V,F,o,o',z,g,h,L,H,A,B,fin,words,root,domain,outside,closed,gf,hf,tab,rows,
    leftRoute,rightRoute,strict,cover,zw,lf,hf',lr,hr',d,c,lanes,al,br⟩


private theorem ms_same_pasted_head {w R n σ u x i d : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w) (in' : M.mem i n) (p : GhMSPaste Z w n σ u x) :
    Rd_entry_d i d x ↔ Rd_entry_d i d σ := by
  have iw := real.1.transitive K n nw i in'
  refine ⟨?_,fun sd => (p i iw d).mpr (.inl ⟨in',sd⟩)⟩
  intro xd
  exact (((p i iw d).mp xd).resolve_right
    (fun ⟨j,jw,add,_⟩ => ms_address_not_early Z real.1 nw jw add in')).2

set_option maxHeartbeats 1700000 in
theorem gh_ms_weave_amalgam {w R I e n D U V F o o' z g h L H A B σ u v t x b y : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w) (enum : M.IsSetBijectionFromTo J e I w)
    (data : GhMSActualRoutes Z w R I e n D U V F o o' z g h L H A B)
    (weave : GhMSWeave (M:=M) w A B u v t)
    (px : GhMSPlayAt Z w R n σ u x) (pb : GhMSPlayAt Z w R n σ v b)
    (py : GhMSPlayAt Z w R n σ t y) :
    GhMSAmalgam (M:=M) w D L H e x b y := by
  let hw := real.1
  let xf := fn0_of_function_l K ((real.2 x).mp px.1)
  let bf := fn0_of_function_l K ((real.2 b).mp pb.1)
  let yf := fn0_of_function_l K ((real.2 y).mp py.1)
  obtain ⟨y',y'f,yam⟩ := gh_martin_amalgamate_codes Z enum data.outside
    data.word_left data.word_right data.word_disjoint data.word_cover xf bf
  have use {W Lane a c : M.Domain} (wf : M.IsSetInjectionFromTo J W U U)
      (route : ∀ i j, Rd_entry_d i j Lane ↔ M.mem i w ∧ M.mem j w ∧ GhMSDigitRoute Z n e W i j)
      (use_lane : ∀ i j d, M.mem j w → Rd_entry_d i j Lane → Rd_entry_d i d a → Rd_entry_d j d t)
      (p : GhMSPaste Z w n σ a c) {s r i d : M.Domain} (sr : Rd_entry_d s r W)
      (ri : Rd_entry_d r i e) (label : GhMSLabel (M:=M) e c s d) : Rd_entry_d i d y := by
    have su := wf.1.input_mem_of_pairMember sr
    have ru := wf.1.output_mem_of_pairMember sr
    obtain ⟨k,sk,kd⟩ := label
    have kr : ¬ M.mem k n := fun kn => ((data.outside s).mp su).2
      ((data.domain s).mpr ⟨enum.1.1.input_mem_of_pairMember sk,k,kn,sk⟩)
    have ir : ¬ M.mem i n := fun in' => ((data.outside r).mp ru).2
      ((data.domain r).mpr ⟨enum.1.1.input_mem_of_pairMember ri,i,in',ri⟩)
    obtain ⟨k',k'w,ka⟩ := ms_address_tail Z hw nw (enum.1.1.output_mem_of_pairMember sk) kr
    obtain ⟨i',i'w,ia⟩ := ms_address_tail Z hw nw (enum.1.1.output_mem_of_pairMember ri) ir
    have edge := (route k' i').mpr ⟨k'w,i'w,s,r,k,i,ka,ia,sk,ri,sr⟩
    exact (gh_martin_paste_digit Z real nw py.2 i'w ia).mpr
      (use_lane k' i' d i'w edge ((gh_martin_paste_digit Z real nw p k'w ka).mp kd))
  have eq : y'=y := by
    apply Fn0_d.ext_l Z.1 y'f yf
    intro i iw
    obtain ⟨d,_,id'⟩ := y'f.2.1 i iw
    refine ⟨d,id',?_⟩
    obtain ⟨r,ri,bits⟩ := (yam i iw d).mp id'
    rcases bits with ⟨rd,k,rk,kd⟩ | ⟨s,sr,label⟩ | ⟨s,sr,label⟩
    · obtain ⟨_,a,an,ra⟩ := (data.domain r).mp rd
      have ek : k=i := enum.1.1.1.2 _ _ _ rk ri
      have ei : i=a := enum.1.1.1.2 _ _ _ ri ra
      have in' : M.mem i n := ei.symm ▸ an
      exact (ms_same_pasted_head Z real nw in' py.2).mpr
        ((ms_same_pasted_head Z real nw in' px.2).mp (ek ▸ kd))
    · exact use data.word_left data.digits_left
        (fun j k a kw l ja => (weave k kw a).mpr (.inl ⟨j,l,ja⟩)) px.2 sr ri label
    · exact use data.word_right data.digits_right
        (fun j k a kw l ja => (weave k kw a).mpr (.inr ⟨j,l,ja⟩)) pb.2 sr ri label
  exact eq ▸ yam

set_option maxHeartbeats 1600000 in
theorem gh_ms_actual_weave_eval {w R I e n D U V F o o' z g h L H A B σ u v t x b y : M.Domain}
    (real : Baire_d J w R) (nw : M.mem n w) (idx : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w)
    (data : GhMSActualRoutes Z w R I e n D U V F o o' z g h L H A B)
    (weave : GhMSWeave (M:=M) w A B u v t)
    (px : GhMSPlayAt Z w R n σ u x) (pb : GhMSPlayAt Z w R n σ v b)
    (py : GhMSPlayAt Z w R n σ t y) :
    (∀ p q a c, Rd_entry_d p q g → M.mem a R → M.mem c R →
      GhMSEval (M:=M) w e x p a → GhMSEval (M:=M) w e y q c → a = c) ∧
    (∀ p q a c, Rd_entry_d p q h → M.mem a R → M.mem c R →
      GhMSEval (M:=M) w e b p a → GhMSEval (M:=M) w e y q c → a = c) := by
  have act := gh_ms_weave_amalgam Z real nw enum data weave px pb py
  have same s d (sd : M.mem s D) (label : GhMSLabel (M:=M) e b s d) :
      GhMSLabel (M:=M) e x s d := by
    obtain ⟨k,sk,kd⟩ := label
    obtain ⟨_,i,in',si⟩ := (data.domain s).mp sd
    have eq : k=i := enum.1.1.1.2 _ _ _ sk si
    exact ⟨i,si,(ms_same_pasted_head Z real nw in' px.2).mpr
      ((ms_same_pasted_head Z real nw in' pb.2).mp (eq ▸ kd))⟩
  exact gh_martin_binary_amalgamation Z real idx enum data.outside
    (fn0_of_function_l K ((real.2 x).mp px.1)) (fn0_of_function_l K ((real.2 b).mp pb.1))
    data.tab data.rows data.closed data.z_mem act same data.left data.right data.left_route data.right_route data.word_left_read data.word_right_read

#print axioms gh_ms_weave_amalgam
#print axioms gh_ms_actual_weave_eval

#print axioms gh_ms_actual_routing

#print axioms gh_ms_numeric_lanes
end UltimateL.Intro.RankMarker
