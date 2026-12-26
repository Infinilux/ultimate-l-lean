import UltimateL_WoodinGHNormProgramNames
import UltimateL_WoodinGHNormNativeHistory
import UltimateL_WoodinGHNormSignedSeedNames
import UltimateL_WoodinGHLocalNameChart
import UltimateL_WoodinGHFlatTermCoverage

/-! Native names with finite *ordinal* coordinates. No internal real
surjection onto the index is assumed. The name graph and well-order of
its ordinal words actually belong to the Jensen successor. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
set_option maxHeartbeats 3400000

private set_predicate NormFiniteWord / normFiniteWord_m (w X p) in M :=
  ⟪∃ n ∈ w, Fn0_d(n,X,p)⟫

include Z in
theorem gh_norm_successor_word_space {V U w X : M.Domain}
    (tv : M.TransitiveSet V) (step : Jh_step_d V U) (hw : M.IsOmega w)
    (wu : M.mem w U) (xu : M.mem X U) (xv : M.MemberSubset X V)
    (rv : Rd_closed_d V) (ne : ∃ q, M.mem q V) :
    ∃ P, M.mem P U ∧ Fseq_space_d J w X P := by
  have vu := (jh_step_spec_l P₀ step).2.2
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ normFiniteWord_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (fn0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases w (fun _=>X),fun _=>w⟩
  obtain ⟨P,pu,law⟩ := gh_norm_successor_separation Z tv step vu φ ρ (Fin.cases wu (fun _=>xu))
  have read p : M.mem p P ↔ M.mem p V ∧ ∃ n, M.mem n w ∧ Fn0_d n X p := by
    rw [law]; simp only [φ,schema_read,normFiniteWord_sat_l Z.1]; rfl
  obtain ⟨q,qv⟩ := ne
  refine ⟨P,pu,fun p=>(read p).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,n,nw,fn⟩
    exact ⟨n,nw,fn0_function_l K fn⟩
  · rintro ⟨n,nw,fn⟩
    exact ⟨rd_finite_seq_mem_l Z hw rv qv nw (fn.mono_target_l J xv),n,nw,fn0_of_function_l K fn⟩

private set_predicate NormLNChartRow / normLNChartRow_m (w f g R C γ FS G A P Q c) in M
    using Z,(ZF.modelsKP Z),Z.1 :=
  ⟪∃ a ∈ Q, ∃ z ∈ C, kpair0_sat_l(c,a,z) ∧ ∃ p ∈ P, ∃ r ∈ R, kpair0_sat_l(a,p,r) ∧
    GhLNRead(w,f,g,R,C,γ,FS,G,A,p,r,z)⟫

private theorem local_chart_row_delta {n} (w f g R C γ FS G A P Q c : Term n) :
    (normLNChartRow_m w f g R C γ FS G A P Q c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (gh_ln_read_delta ..))))))

variable {w f g R C γ FS G X P A V : M.Domain}

include Z in
set_option maxHeartbeats 1700000 in
theorem gh_norm_successor_chart_of_spaces
    (tv : M.TransitiveSet V) (step : Jh_step_d V X)
    (wX : M.mem w X) (fX : M.mem f X) (gX : M.mem g X) (rX : M.mem R X)
    (cX : M.mem C X) (γX : M.mem γ X) (fsX : M.mem FS X) (jgX : M.mem G X)
    (aX : M.mem A X) (pX : M.mem P X) :
    ∃ Chart, M.mem Chart X ∧ ∀ p r z,
      GhLocalNameVal Chart p r z ↔ M.mem p P ∧ M.mem r R ∧ GhLNRead w f g R C γ FS G A p r z := by
  have rud := (jh_step_spec_l P₀ step).1
  obtain ⟨Q,qX,prod⟩ := gh_club_product Z rud pX rX
  obtain ⟨Box,bX,box⟩ := gh_club_product Z rud qX cX
  let φ : Delta0UnarySchema 11 := {
    code := closedₛ normLNChartRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest
    delta0 := deltaₛ local_chart_row_delta .. }
  let ρ : Env M 11 := ⟨fun i => [w,f,g,R,C,γ,FS,G,A,P,Q].get i,fun _ => w⟩
  have vals : ∀ i, M.mem (ρ.bound i) X := Fin.cases wX (Fin.cases fX (Fin.cases gX
    (Fin.cases rX (Fin.cases cX (Fin.cases γX (Fin.cases fsX (Fin.cases jgX
      (Fin.cases aX (Fin.cases pX (Fin.cases qX (fun i => i.elim0)))))))))))
  obtain ⟨Chart,inX,filter⟩ := gh_norm_successor_separation Z tv step bX φ ρ vals
  have cut c : M.mem c Chart ↔ M.mem c Box ∧ NormLNChartRow w f g R C γ FS G A P Q c := by
    rw [filter]
    simp only [φ,schema_read,normLNChartRow_sat_l Z]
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


private set_predicate NormLNBefore / normLNBefore_m (w γ a b) in M :=
  ⟪∃ i ∈ w, (∀ j ∈ i, ∀ a' ∈ γ, rd_entry0_sat_l(j,a',a) ↔ rd_entry0_sat_l(j,a',b)) ∧
    ∃ a' ∈ γ, ∃ b' ∈ γ, rd_entry0_sat_l(i,a',a) ∧ rd_entry0_sat_l(i,b',b) ∧ a' ∈ b'⟫

private theorem local_before_delta {n} (w γ a b : Term n) :
    (normLNBefore_m w γ a b).IsDelta0 :=
  .existsMem _ (.conj (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
    (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem _ _))))))

private set_predicate NormLNLex / normLNLex_m (w γ a b) in M using Z.1 :=
  ⟪∃ n ∈ w, ∃ m ∈ w, Fn0_d(n,γ,a) ∧ Fn0_d(m,γ,b) ∧
    (n ∈ m ∨ (Formula.satisfies_extensionalEq_iff_eq(n,m) ∧ NormLNBefore(w,γ,a,b)))⟫

private theorem local_lex_delta {n} (w γ a b : Term n) :
    (normLNLex_m w γ a b).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.disj (.mem _ _) (.conj (.atom _ _ _) (local_before_delta ..))))))

include Z in
private theorem gh_ln_before_iff {a b n : M.Domain} (af : Fn0_d n γ a) (bf : Fn0_d n γ b) :
    NormLNBefore w γ a b ↔ GhBefore w a b := by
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
private theorem gh_ln_lex_iff {a b : M.Domain} : NormLNLex (M := M) w γ a b ↔ GhMSLengthLex w γ a b := by
  constructor
  · rintro ⟨n,nw,m,mw,af,bf,lt|⟨rfl,lt⟩⟩
    · exact ⟨n,nw,m,mw,af,bf,.inl lt⟩
    · exact ⟨n,nw,n,nw,af,bf,.inr ⟨rfl,(gh_ln_before_iff Z af bf).mp lt⟩⟩
  · rintro ⟨n,nw,m,mw,af,bf,lt|⟨rfl,lt⟩⟩
    · exact ⟨n,nw,m,mw,af,bf,.inl lt⟩
    · exact ⟨n,nw,n,nw,af,bf,.inr ⟨rfl,(gh_ln_before_iff Z af bf).mpr lt⟩⟩

private set_predicate NormLNOrder / normLNOrder_m (w γ P c) in M using Z.1 :=
  ⟪∃ p ∈ P, ∃ r ∈ P, kpair0_sat_l(c,p,r) ∧ NormLNLex(w,γ,p,r)⟫

private theorem local_order_delta {n} (w γ P c : Term n) :
    (normLNOrder_m w γ P c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (local_lex_delta ..)))

include Z in
theorem gh_norm_successor_name_order
    (tv : M.TransitiveSet V) (step : Jh_step_d V X)
    (hw : M.IsOmega w) (wg : M.mem w X) (gX : M.mem γ X) (og : M.IsOrdinal γ)
    (pX : M.mem P X) (words : Fseq_space_d J w γ P) :
    ∃ L, M.mem L X ∧ M.IsSetCodedWellOrder J L P ∧ ∀ a b,
      Rd_entry_d a b L ↔ M.mem a P ∧ M.mem b P ∧ GhMSLengthLex w γ a b := by
  have rud := (jh_step_spec_l P₀ step).1
  obtain ⟨Q,qX,prod⟩ := gh_club_product Z rud pX pX
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ normLNOrder_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ local_order_delta .. }
  let ρ : Env M 3 := ⟨fun i => [w,γ,P].get i,fun _ => w⟩
  obtain ⟨L,lX,filter⟩ := gh_norm_successor_separation Z tv step qX φ ρ
    (Fin.cases wg (Fin.cases gX (Fin.cases pX (fun i => i.elim0))))
  have cut c : M.mem c L ↔ M.mem c Q ∧ NormLNOrder w γ P c := by
    rw [filter]
    simp only [φ,schema_read,normLNOrder_sat_l Z Z]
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


include Z in
theorem gh_norm_native_ordinal_name_chart {w R f g S α V U F : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ts : M.TransitiveSet S)
    (stage : Ja_d S α V) (step : Jh_step_d V U) (nz : ∃ i, M.mem i α)
    (rs : M.mem R S) (su : M.mem S U) (au : M.mem α U)
    (fu : M.mem F U) (fs : GhNormPartialNames (M:=M) R S F) :
    ∃ W O Q Chart, M.mem W U ∧ M.mem O U ∧ M.mem Q U ∧ M.mem Chart U ∧
      Fseq_space_d J w α W ∧ M.IsSetCodedWellOrder J O W ∧ M.IsCartesianProduct J Q W R ∧
      (∀ y, M.mem y V → ∃ p r, M.mem p W ∧ M.mem r R ∧ GhLocalNameVal Chart p r y) ∧
      ∀ p r y z, GhLocalNameVal Chart p r y → GhLocalNameVal Chart p r z → y=z := by
  have tv := ja_transitive_l S P₀ ts stage.2
  have tr := jh_step_transitive_l P₀ tv step
  obtain ⟨rud,sub,vu⟩ := jh_step_spec_l P₀ step
  have rv := ja_seed_l S P₀ stage.2 R rs
  have ru := sub R rv
  have rudV := gh_flat_closed_stage Z stage nz
  obtain ⟨_,_,wv,_⟩ := gh_rud_closed_real_core Z real rudV rv
  have wu := sub w wv
  obtain ⟨W,wu',words⟩ := gh_norm_successor_word_space Z tv step real.1 wu au
    (fun i ia=>ja_ordinal_subset_l P₀ ts stage.1 stage.2 i ia) rudV ⟨R,rv⟩
  obtain ⟨A,aa,space⟩ := gh_norm_successor_word_space Z tv step real.1 wu vu
    (fun _ h=>h) rudV ⟨R,rv⟩
  obtain ⟨L,lu,onto,field⟩ := gh_norm_partial_names_clean Z tv step ru su fu fs
  obtain ⟨G,gu,_,hist⟩ := gh_norm_jensen_native_history_graph Z ts stage step
  obtain ⟨B,bu,readB⟩ := rud.exists_l K .range gu gu gu
  obtain ⟨D,_,readD⟩ := rud.union_l K su bu
  have gen y : M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i α ∧ Rd_entry_d i y G := by
    rw [readD,readB]
    exact or_congr_right ⟨fun ⟨i,iy⟩=>⟨i,((hist i y).mp iy).1,iy⟩,fun ⟨i,_,iy⟩=>⟨i,iy⟩⟩
  have flat y : M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i α ∧ Relative.Ja_value_d S i y :=
    (gen y).trans (or_congr Iff.rfl (exists_congr fun i=>⟨fun ⟨_,iy⟩=>(hist i y).mp iy,
      fun h=>⟨h.1,(hist i y).mpr h⟩⟩))
  have closure := ja_flat_rudimentary Z stage nz flat
  have fr := tr R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gr := tr R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨Chart,cu,law⟩ := gh_norm_successor_chart_of_spaces Z tv step wu fr gr ru vu au lu gu aa wu'
  obtain ⟨O,ou,order,_⟩ := gh_norm_successor_name_order Z tv step real.1 wu au stage.1 wu' words
  obtain ⟨Q,qu,prod⟩ := gh_club_product Z rud wu' ru
  refine ⟨W,O,Q,Chart,wu',ou,qu,cu,words,order,prod,?_,?_⟩
  · intro y yv
    obtain ⟨p,pp,r,rr,read⟩ := gh_ln_cover Z real idx space words nz closure gen onto yv
    exact ⟨p,r,pp,rr,(law p r y).mpr ⟨pp,rr,read⟩⟩
  · intro p r y z a b
    exact gh_ln_read_unique Z real idx field (fun i x y ix iy=>ja_value_unique_l S P₀
      ((hist i x).mp ix).2 ((hist i y).mp iy).2) ((law p r y).mp a).2.2 ((law p r z).mp b).2.2


#print axioms gh_norm_native_ordinal_name_chart
#print axioms gh_norm_successor_word_space
#print axioms gh_norm_successor_chart_of_spaces
#print axioms gh_norm_successor_name_order
end UltimateL.Intro.RankMarker
