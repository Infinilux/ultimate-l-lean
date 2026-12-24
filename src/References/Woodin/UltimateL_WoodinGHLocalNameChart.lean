import UltimateL_WoodinGHLocalNameRead
import UltimateL_WoodinGHMartinSourceLex

/-! The finite-name relation and its length-lex order are elements of
the taller Jensen stage. Its only quantified value tables range over the
actual finite-word container from LocalNameStorage. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhLocalNameVal (Chart p r z : M.Domain) : Prop :=
  ∃ a, KPair_d M a p r ∧ Rd_entry_d a z Chart

private set_predicate GhLNChartRow / ghLNChartRow_m (w f g R C γ FS G A P Q c) in M
    using Z,(ZF.modelsKP Z),Z.1 :=
  ⟪∃ a ∈ Q, ∃ z ∈ C, kpair0_sat_l(c,a,z) ∧ ∃ p ∈ P, ∃ r ∈ R, kpair0_sat_l(a,p,r) ∧
    GhLNRead(w,f,g,R,C,γ,FS,G,A,p,r,z)⟫

private theorem local_chart_row_delta {n} (w f g R C γ FS G A P Q c : Term n) :
    (ghLNChartRow_m w f g R C γ FS G A P Q c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (gh_ln_read_delta ..))))))

variable {w f g R S C γ FS G β X P A : M.Domain}

include Z in
set_option maxHeartbeats 1700000 in
theorem gh_local_name_chart_of_spaces
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (wX : M.mem w X) (fX : M.mem f X) (gX : M.mem g X) (rX : M.mem R X)
    (cX : M.mem C X) (γX : M.mem γ X) (fsX : M.mem FS X) (jgX : M.mem G X)
    (aX : M.mem A X) (pX : M.mem P X) :
    ∃ Chart, M.mem Chart X ∧ ∀ p r z,
      GhLocalNameVal Chart p r z ↔ M.mem p P ∧ M.mem r R ∧ GhLNRead w f g R C γ FS G A p r z := by
  have rud := plain_jensen_limit_rud Z lim up
  obtain ⟨Q,qX,prod⟩ := gh_club_product Z rud pX rX
  obtain ⟨Box,bX,box⟩ := gh_club_product Z rud qX cX
  let φ : Delta0UnarySchema 11 := {
    code := closedₛ ghLNChartRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest
    delta0 := deltaₛ local_chart_row_delta .. }
  let ρ : Env M 11 := ⟨fun i => [w,f,g,R,C,γ,FS,G,A,P,Q].get i,fun _ => w⟩
  have vals : ∀ i, M.mem (ρ.bound i) X := Fin.cases wX (Fin.cases fX (Fin.cases gX
    (Fin.cases rX (Fin.cases cX (Fin.cases γX (Fin.cases fsX (Fin.cases jgX
      (Fin.cases aX (Fin.cases pX (Fin.cases qX (fun i => i.elim0)))))))))))
  obtain ⟨Chart,inX,filter⟩ := plain_jensen_limit_separation Z lim trS up bX φ ρ vals
  have cut c : M.mem c Chart ↔ M.mem c Box ∧ GhLNChartRow w f g R C γ FS G A P Q c := by
    rw [filter]
    simp only [φ,schema_read,ghLNChartRow_sat_l Z]
    rfl
  refine ⟨Chart,inX,fun p r z => ⟨?_,?_⟩⟩
  · rintro ⟨a,ar,c,cz,cc⟩
    obtain ⟨_,b,_,y,_,cy,p',pp,r',rr,br,read⟩ := (cut c).mp cc
    obtain ⟨rfl,rfl⟩ := J.injective cz cy
    obtain ⟨rfl,rfl⟩ := J.injective ar br
    exact ⟨pp,rr,read⟩
  · rintro ⟨pP,rR,read⟩
    obtain ⟨a,ar⟩ := J.total p r
    obtain ⟨c,cz⟩ := J.total a z
    have zC := gh_ln_read_bound read
    have aQ := (prod a).mpr ⟨p,pP,r,rR,ar⟩
    exact ⟨a,ar,c,cz,(cut c).mpr ⟨(box c).mpr ⟨a,aQ,z,zC,cz⟩,a,aQ,z,zC,cz,p,pP,r,rR,ar,read⟩⟩

include Z in
theorem gh_local_name_chart
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (rX : M.mem R X) (cX : M.mem C X) (γX : M.mem γ X) (fsX : M.mem FS X) (jgX : M.mem G X) :
    ∃ P A Chart, M.mem P X ∧ Fseq_space_d J w γ P ∧ M.mem A X ∧ Fseq_space_d J w C A ∧ M.mem Chart X ∧
      ∀ p r z, GhLocalNameVal Chart p r z ↔ M.mem p P ∧ M.mem r R ∧ GhLNRead w f g R C γ FS G A p r z := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS up.2
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim up) rX
  have fX := tr R rX f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gX := tr R rX g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨P,pX,words⟩ := gh_local_finite_word_space Z real.1 lim trS up wX γX
  obtain ⟨A,aX,table⟩ := gh_local_finite_word_space Z real.1 lim trS up wX cX
  obtain ⟨Chart,chartX,law⟩ := gh_local_name_chart_of_spaces Z lim trS up wX fX gX rX cX γX fsX jgX aX pX
  exact ⟨P,A,Chart,pX,words,aX,table,chartX,law⟩

private set_predicate GhLNBefore / ghLNBefore_m (w γ a b) in M :=
  ⟪∃ i ∈ w, (∀ j ∈ i, ∀ a' ∈ γ, rd_entry0_sat_l(j,a',a) ↔ rd_entry0_sat_l(j,a',b)) ∧
    ∃ a' ∈ γ, ∃ b' ∈ γ, rd_entry0_sat_l(i,a',a) ∧ rd_entry0_sat_l(i,b',b) ∧ a' ∈ b'⟫

private theorem local_before_delta {n} (w γ a b : Term n) :
    (ghLNBefore_m w γ a b).IsDelta0 :=
  .existsMem _ (.conj (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
    (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem _ _))))))

private set_predicate GhLNLex / ghLNLex_m (w γ a b) in M using Z.1 :=
  ⟪∃ n ∈ w, ∃ m ∈ w, Fn0_d(n,γ,a) ∧ Fn0_d(m,γ,b) ∧
    (n ∈ m ∨ (Formula.satisfies_extensionalEq_iff_eq(n,m) ∧ GhLNBefore(w,γ,a,b)))⟫

private theorem local_lex_delta {n} (w γ a b : Term n) :
    (ghLNLex_m w γ a b).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.disj (.mem _ _) (.conj (.atom _ _ _) (local_before_delta ..))))))

include Z in
private theorem gh_ln_before_iff {a b n : M.Domain} (af : Fn0_d n γ a) (bf : Fn0_d n γ b) :
    GhLNBefore w γ a b ↔ GhBefore w a b := by
  constructor
  · rintro ⟨i,iw,agree,a',aγ,b',_,ia,ib,lt⟩
    refine ⟨i,iw,?_,a',ia,?_⟩
    · intro j ji d
      exact ⟨fun ja => (agree j ji d (af.bound_l ja).2).mp ja,
        fun jb => (agree j ji d (bf.bound_l jb).2).mpr jb⟩
    · intro d id'
      exact (fn0_function_l K bf).1.2 i b' d ib id' ▸ lt
  · rintro ⟨i,iw,agree,a',ia,lt⟩
    obtain ⟨b',bg,ib⟩ := bf.2.1 i (af.bound_l ia).1
    exact ⟨i,iw,fun j hj d _ => agree j hj d,a',(af.bound_l ia).2,b',bg,ia,ib,lt b' ib⟩

include Z in
private theorem gh_ln_lex_iff {a b : M.Domain} : GhLNLex (M := M) w γ a b ↔ GhMSLengthLex w γ a b := by
  constructor
  · rintro ⟨n,nw,m,mw,af,bf,lt|⟨rfl,lt⟩⟩
    · exact ⟨n,nw,m,mw,af,bf,.inl lt⟩
    · exact ⟨n,nw,n,nw,af,bf,.inr ⟨rfl,(gh_ln_before_iff Z af bf).mp lt⟩⟩
  · rintro ⟨n,nw,m,mw,af,bf,lt|⟨rfl,lt⟩⟩
    · exact ⟨n,nw,m,mw,af,bf,.inl lt⟩
    · exact ⟨n,nw,n,nw,af,bf,.inr ⟨rfl,(gh_ln_before_iff Z af bf).mpr lt⟩⟩

private set_predicate GhLNOrder / ghLNOrder_m (w γ P c) in M using Z.1 :=
  ⟪∃ p ∈ P, ∃ r ∈ P, kpair0_sat_l(c,p,r) ∧ GhLNLex(w,γ,p,r)⟫

private theorem local_order_delta {n} (w γ P c : Term n) :
    (ghLNOrder_m w γ P c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (local_lex_delta ..)))

include Z in
theorem gh_local_name_order
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (hw : M.IsOmega w) (wg : M.mem w X) (gX : M.mem γ X) (og : M.IsOrdinal γ)
    (pX : M.mem P X) (words : Fseq_space_d J w γ P) :
    ∃ L, M.mem L X ∧ M.IsSetCodedWellOrder J L P ∧ ∀ a b,
      Rd_entry_d a b L ↔ M.mem a P ∧ M.mem b P ∧ GhMSLengthLex w γ a b := by
  have rud := plain_jensen_limit_rud Z lim up
  obtain ⟨Q,qX,prod⟩ := gh_club_product Z rud pX pX
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ghLNOrder_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ local_order_delta .. }
  let ρ : Env M 3 := ⟨fun i => [w,γ,P].get i,fun _ => w⟩
  obtain ⟨L,lX,filter⟩ := plain_jensen_limit_separation Z lim trS up qX φ ρ
    (Fin.cases wg (Fin.cases gX (Fin.cases pX (fun i => i.elim0))))
  have cut c : M.mem c L ↔ M.mem c Q ∧ GhLNOrder w γ P c := by
    rw [filter]
    simp only [φ,schema_read,ghLNOrder_sat_l Z Z]
    rfl
  have law a b : Rd_entry_d a b L ↔ M.mem a P ∧ M.mem b P ∧ GhMSLengthLex w γ a b := by
    constructor
    · rintro ⟨c,ab,cl⟩
      obtain ⟨_,p,pp,r,rp,pr,lex⟩ := (cut c).mp cl
      obtain ⟨rfl,rfl⟩ := J.injective ab pr
      exact ⟨pp,rp,(gh_ln_lex_iff Z).mp lex⟩
    · rintro ⟨ap,bp,lex⟩
      obtain ⟨c,pr⟩ := J.total a b
      exact ⟨c,pr,(cut c).mpr ⟨(prod c).mpr ⟨a,ap,b,bp,pr⟩,a,ap,b,bp,pr,(gh_ln_lex_iff Z).mpr lex⟩⟩
  obtain ⟨L',ord,old⟩ := gh_ms_length_lex_wellorder Z hw og (W:=P) (fun a ap =>
    ((words a).mp ap).imp fun _ h => ⟨h.1,fn0_of_function_l K h.2⟩)
  have rel : M.IsSetRelation J L := fun c cl => by
    obtain ⟨_,a,_,b,_,pr,_⟩ := (cut c).mp cl
    exact ⟨a,b,pr⟩
  have eq := rel.eq_of_pairMember_iff Z.1 ord.1.1 (fun a b => (law a b).trans (old a b).symm)
  exact ⟨L,lX,eq.symm ▸ ord,law⟩

#print axioms gh_local_name_chart
#print axioms gh_local_name_order
end UltimateL.Intro.RankMarker
