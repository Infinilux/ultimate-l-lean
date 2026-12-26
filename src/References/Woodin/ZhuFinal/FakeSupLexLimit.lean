import FakeSupGrowingChart
import UBScaleLexOrdinal
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000
include Z

theorem lex_coordinate_le {w Λ p n f g a b : M.Domain}
    (hw:M.IsOmega w) (_oΛ:M.IsOrdinal Λ) (pw:M.mem p w) (np:M.mem n p)
    (ff:Fn0_d w Λ f) (gf:Fn0_d w Λ g) (fa:Rd_entry_d n a f) (gb:Rd_entry_d n b g)
    (ag:PrefixAgreement n Λ f g) (le:LexPrefixLE p Λ f g) :
    a=b ∨ M.mem a b := by
  rcases le with same|⟨i,ip,prev,c,cΛ,d,dΛ,ic,id,cd⟩
  · exact .inl ((fn0_function_l K gf).1.2 n a b (same n np a (ff.bound_l fa).2 fa) gb)
  have op := (hw.isOrdinal K).mem pw
  rcases KP.ordinal_trichotomy_l K (op.mem ip) (op.mem np) with eq|lt|gt
  · subst i
    obtain rfl := (fn0_function_l K ff).1.2 n c a ic fa
    obtain rfl := (fn0_function_l K gf).1.2 n d b id gb
    exact .inr cd
  · have eq := (fn0_function_l K gf).1.2 i c d (ag i lt c cΛ ic) id
    exact (KP.mem_irrefl_d K c (eq.symm ▸ cd)).elim
  · exact .inl ((fn0_function_l K gf).1.2 n a b (prev n gt a (ff.bound_l fa).2 fa) gb)

set_predicate EventualLexPrefix / eventualLexPrefix_m (w Λ Y F n) in M :=
  ⟪∃ m∈w,∀ i∈w,¬i∈m → ∀ j∈w,¬j∈m → ∀ f∈Y,∀ g∈Y,
    rd_entry0_sat_l(i,f,F) → rd_entry0_sat_l(j,g,F) → PrefixAgreement(n,Λ,f,g)⟫

private theorem not_lt_trans {w a b c:M.Domain} (hw:M.IsOmega w)
    (_aw:M.mem a w) (bw:M.mem b w) (cw:M.mem c w)
    (nab:¬M.mem a b) (nbc:¬M.mem b c) : ¬M.mem a c := by
  intro ac
  rcases KP.ordinal_trichotomy_l K (hw.members_areOrdinals K b bw) (hw.members_areOrdinals K c cw) with eq|lt|gt
  · exact nab (eq.symm ▸ ac)
  · exact nbc lt
  · exact nab ((hw.members_areOrdinals K b bw).transitive c gt a ac)

private theorem coord_stabilizes {w Λ Y F n q m : M.Domain}
    (hw:M.IsOmega w) (oΛ:M.IsOrdinal Λ) (nw:M.mem n w)
    (qw:M.mem q w) (nq:M.SuccessorOf q n) (mw:M.mem m w)
    (ff:M.IsSetFunctionFromTo J F w Y)
    (words:∀ f,M.mem f Y→Fn0_d w Λ f)
    (old:∀ i,M.mem i w→¬M.mem i m→∀ j,M.mem j w→¬M.mem j m→
      ∀ f,M.mem f Y→∀ g,M.mem g Y→Rd_entry_d i f F→Rd_entry_d j g F→PrefixAgreement n Λ f g)
    (decrease:∀ i j f g,M.SuccessorOf j i→Rd_entry_d i f F→Rd_entry_d j g F→LexPrefixLE i Λ g f) :
    EventualLexPrefix w Λ Y F q := by
  have ord := hw.members_areOrdinals K
  obtain ⟨b,bw,bm,bq⟩ : ∃ b,M.mem b w∧¬M.mem b m∧¬M.mem b q := by
    rcases KP.ordinal_trichotomy_l K (ord m mw) (ord q qw) with eq|lt|gt
    · exact ⟨m,mw,KP.mem_irrefl_d K m,eq ▸ KP.mem_irrefl_d K m⟩
    · exact ⟨q,qw,fun qm=>KP.mem_irrefl_d K m ((ord m mw).transitive q qm m lt),
        KP.mem_irrefl_d K q⟩
    · exact ⟨m,mw,KP.mem_irrefl_d K m,fun mq=>KP.mem_irrefl_d K q ((ord q qw).transitive m mq q gt)⟩
  have toM i (iw:M.mem i w) (ib:¬M.mem i b) := not_lt_trans Z hw iw bw mw ib bm
  have toN i (iw:M.mem i w) (ib:¬M.mem i b) : M.mem n i := by
    have iq := not_lt_trans Z hw iw bw qw ib bq
    rcases KP.ordinal_trichotomy_l K (ord q qw) (ord i iw) with eq|lt|gt
    · exact eq ▸ nq.predecessor_mem
    · exact (ord i iw).transitive q lt n nq.predecessor_mem
    · exact (iq gt).elim
  have monotone i j f g a c (ij:M.SuccessorOf j i) (ib:¬M.mem i b)
      (if':Rd_entry_d i f F) (jg:Rd_entry_d j g F) (na:Rd_entry_d n a f) (nc:Rd_entry_d n c g) :
      c=a ∨ M.mem c a := by
    have iw := ff.input_mem_of_pairMember if'
    have jw := ff.input_mem_of_pairMember jg
    have jb : ¬M.mem j b := fun jb=>ib ((ord b bw).transitive j jb i ij.predecessor_mem)
    exact lex_coordinate_le Z hw oΛ iw (toN i iw ib) (words g (ff.output_mem_of_pairMember jg))
      (words f (ff.output_mem_of_pairMember if')) nc na
      (old j jw (toM j jw jb) i iw (toM i iw ib) g (ff.output_mem_of_pairMember jg)
        f (ff.output_mem_of_pairMember if') jg if') (decrease i j f g ij if' jg)
  obtainₛ V,vr := ⟪a∈Λ | ∃ i∈w,¬i∈b ∧ ∃ f∈Y,rd_entry0_sat_l(i,f,F) ∧ rd_entry0_sat_l(n,a,f)⟫
  obtain ⟨f,fY,bf⟩ := ff.2.2 b bw
  obtain ⟨a,aΛ,na⟩ := (words f fY).2.1 n nw
  obtain ⟨v,vV,min⟩ := KP.mem_minimal_exists_d K ⟨a,(vr a).mpr ⟨aΛ,b,bw,KP.mem_irrefl_d K b,f,fY,bf,na⟩⟩
  obtain ⟨vΛ,h,hw',hb,g,gY,hg,nv⟩ := (vr v).mp vV
  have stable (i:M.Domain) (iw:M.mem i w) (ih:¬M.mem i h)
      (t:M.Domain) (it:Rd_entry_d i t F) : Rd_entry_d n v t := by
    apply Classical.byContradiction
    intro bad
    obtainₛ B,br := ⟪k∈w | ¬k∈h ∧ ∃ s∈Y,rd_entry0_sat_l(k,s,F) ∧ ¬rd_entry0_sat_l(n,v,s)⟫
    obtain ⟨k,kB,least⟩ := KP.mem_minimal_exists_d K ⟨i,(br i).mpr ⟨iw,ih,t,ff.output_mem_of_pairMember it,it,bad⟩⟩
    obtain ⟨kw,kh,s,sY,ks,nos⟩ := (br k).mp kB
    have hk : M.mem h k := by
      rcases KP.ordinal_trichotomy_l K (ord h hw') (ord k kw) with eq|lt|gt
      · exact (nos ((ff.1.2 k g s (eq ▸ hg) ks) ▸ nv)).elim
      · exact lt
      · exact (kh gt).elim
    obtain ⟨p,pw,pk⟩ := hw.exists_predecessor_of_mem_of_nonempty Z kw ⟨h,hk⟩
    have ph : ¬M.mem p h := fun ph=>by
      rcases (pk h).mp hk with hp|eq
      · exact KP.mem_irrefl_d K p ((ord p pw).transitive h hp p ph)
      · exact KP.mem_irrefl_d K p ((Z.1.eq_of_same_members h p eq) ▸ ph)
    obtain ⟨u,uY,pu⟩ := ff.2.2 p pw
    have uv : Rd_entry_d n v u := Classical.byContradiction fun no=>
      least p ((br p).mpr ⟨pw,ph,u,uY,pu,no⟩) pk.predecessor_mem
    obtain ⟨c,cΛ,nc⟩ := (words s sY).2.1 n nw
    have pb := not_lt_trans Z hw pw hw' bw ph hb
    rcases monotone p k u s v c pk pb pu ks uv nc with eq|lt
    · exact nos (eq ▸ nc)
    · exact min c ((vr c).mpr ⟨cΛ,k,kw,not_lt_trans Z hw kw hw' bw kh hb,s,sY,ks,nc⟩) lt
  refine ⟨h,hw',fun i iw ih j jw jh t tY s sY it js=>?_⟩
  have ag := old i iw (toM i iw (not_lt_trans Z hw iw hw' bw ih hb))
    j jw (toM j jw (not_lt_trans Z hw jw hw' bw jh hb)) t tY s sY it js
  intro k kq c cΛ kc
  rcases (nq k).mp kq with kn|eq
  · exact ag k kn c cΛ kc
  · have eqkn := Z.1.eq_of_same_members k n eq
    subst k
    have cv := (fn0_function_l K (words t tY)).1.2 n v c (stable i iw ih t it) kc
    exact cv ▸ stable j jw jh s js

/-- Lex vectors with nonincreasing prefixes whose lengths grow through the
actual omega eventually stabilize in each fixed finite prefix. -/
theorem growing_lex_stabilizes {w Λ Y F : M.Domain}
    (hw:M.IsOmega w) (oΛ:M.IsOrdinal Λ)
    (ff:M.IsSetFunctionFromTo J F w Y)
    (words:∀ f,M.mem f Y→Fn0_d w Λ f)
    (decrease:∀ i j f g,M.SuccessorOf j i→Rd_entry_d i f F→Rd_entry_d j g F→LexPrefixLE i Λ g f) :
    ∀ n,M.mem n w→EventualLexPrefix w Λ Y F n := by
  apply hw.induction (fun n=>EventualLexPrefix w Λ Y F n)
  · obtainₛ C,cr := ⟪n∈w | EventualLexPrefix(w,Λ,Y,F,n)⟫
    exact ⟨C,cr⟩
  · intro z empty
    obtain ⟨m,_,mw⟩ := hw.1.1
    exact ⟨m,mw,fun i _ _ j _ _ f _ g _ _ _ k kz _ _ _=>(empty k kz).elim⟩
  · intro n nw ih q nq
    obtain ⟨m,mw,old⟩ := ih
    obtain ⟨q',nq',q'w⟩ := hw.1.2 n nw
    have qw := (nq'.eq Z.1 nq) ▸ q'w
    exact coord_stabilizes Z hw oΛ nw qw nq mw ff words old decrease

#print axioms lex_coordinate_le
#print axioms growing_lex_stabilizes
end UltimateL.RouteUniform
