import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Ideal.ClubNormal
import YesMetaZFC.SetTheory.Ideal.Nonstationary
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.Tactic.DSL.SetTheory

/-!
# Splitting the points of cofinality ω used in Claim 2.17.2.1

The argument takes place entirely inside an arbitrary model of ZFC.
A single coordinate of a ladder system has unboundedly many stationary
fibres. No enumeration of the external ordinals of the model is used.
-/
namespace UltimateL.Slices
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} {ω κ S F n b : M.Domain} (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
variable (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)

set_predicate LadderAt / ladderAt_m (ω α f) in M :=
  ⟪Fn0_d(ω,α,f) ∧ ∀ b ∈ α, ∃ n ∈ ω, ∃ i ∈ α, b ∈ i ∧ rd_entry0_sat_l(n,i,f)⟫

structure Ladder {M : Structure.{u}} (C : M.Models ZFC) (ω κ S F : M.Domain) : Prop where
  stationary : Oc_stationary_d (M := M) κ S
  above : ∀ a, M.mem a S → M.mem ω a
  cf : ∀ a, M.mem a S → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω a
  covers : ∀ a, M.mem a S → ∃ f, Rd_entry_d (M := M) a f F
  unique : ∀ a f g, Rd_entry_d (M := M) a f F → Rd_entry_d (M := M) a g F → f = g
  sequence : ∀ a f, Rd_entry_d (M := M) a f F → LadderAt (M := M) ω a f

include hw wk reg

theorem ladders : ∃ S F, Ladder C ω κ S F := by
  obtainₛ S, spec := ⟪a ∈ κ | ω ∈ a ∧ Formula.satisfies_isCofinality_iff(ω,a)⟫ using I
  have tr : M.IsRegularCardinal I ω :=
    (ZF.cf_omega_iff_l I Z hw).mpr ((hw.isLimitOrdinal K).hasCofinalOrdinalSequence_self Z I)
  have st : Oc_stationary_d (M := M) κ S := by
    refine ⟨fun a ha => ((spec a).mp ha).1,?_⟩
    intro B cb
    obtain ⟨T,ct,ht⟩ := oc_tail_club_l K reg.isLimitOrdinal wk
    obtain ⟨L,cl,hl⟩ := oc_inter_club_l I Z hw wk reg cb ct
    obtain ⟨a,al,cf⟩ := oc_club_cf_member_l I C reg tr wk cl
    obtain ⟨ab,at'⟩ := (hl a).mp al
    exact ⟨a,(spec a).mpr ⟨cl.1.1 a al,((ht a).mp at').2,cf⟩,ab⟩
  obtain ⟨P,pow⟩ := ZF.exists_functionSpace Z I ω κ
  let φ : BinarySchema 1 := { code := closedₛ ladderAt_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have read a f : φ.denote ρ a f ↔ LadderAt (M := M) ω a f :=
    readₛ ladderAt_sat_l Z.1 ..
  obtain ⟨F,fn,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := S) (Y := P) (by
    intro a ha
    obtain ⟨ak,_,cf⟩ := (spec a).mp ha
    obtain ⟨f,hf⟩ := (ZF.cf_omega_iff_l I Z hw).mp cf
    have ff := hf.isSetFunctionFromTo
    have fk := ff.mono_target_l I (reg.isCardinal.1.transitive _ ak)
    refine ⟨f,(pow f).mpr fk,(read _ _).mpr ⟨fn0_of_function_l K ff,?_⟩⟩
    intro b ba
    obtain ⟨R,r,un⟩ := hf.isLimit.2.2
    obtain ⟨i,ir,bi⟩ := (un _).mp ba
    obtain ⟨n,ni⟩ := (r i).mp ir
    exact ⟨n,ff.input_mem_of_pairMember ni,i,ff.output_mem_of_pairMember ni,bi,ni⟩)
  exact ⟨S,F,st,fun a h => ((spec a).mp h).2.1,fun a h => ((spec a).mp h).2.2,
    fun a h => (fn.2.2 a h).imp (fun _ t => t.2),fn.1.2,
    fun a f af => (read a f).mp (sel a f af)⟩

set_predicate Value / value_m (F n a i) in M :=
  ⟪∃ f, rd_entry0_sat_l(a,f,F) ∧ rd_entry0_sat_l(n,i,f)⟫

set_predicate ChoiceAt / choiceAt_m (F b a n) in M :=
  ⟪∃ i, b ∈ i ∧ Value(F,n,a,i)⟫

set_predicate AboveAt / aboveAt_m (F n b a i) in M :=
  ⟪b ∈ i ∧ Value(F,n,a,i)⟫

set_predicate StationaryValue / stationaryValue_m (κ S F n i) in M :=
  ⟪∃ T, Oc_stationary_d(κ,T) ∧ ∀ a ∈ T, a ∈ S ∧ Value(F,n,a,i)⟫

set_predicate Bound / bound_m (κ S F n b) in M :=
  ⟪∀ i ∈ κ, b ∈ i → ¬ StationaryValue(κ,S,F,n,i)⟫

theorem press {m : Nat} {T B : M.Domain} (stat : Oc_stationary_d (M := M) κ T)
    (φ : BinarySchema m) (ρ : Env M m)
    (choice : ∀ a, M.mem a T → ∃ i, M.mem i B ∧ φ.denote ρ a i)
    (low : ∀ a i, M.mem a T → M.mem i B → φ.denote ρ a i → M.mem i a) :
    ∃ i U, M.mem i B ∧ Oc_stationary_d (M := M) κ U ∧
      ∀ a, M.mem a U → M.mem a T ∧ φ.denote ρ a i := by
  obtain ⟨f,ff,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := T) (Y := B) choice
  have down a i (ai : Rd_entry_d (M := M) a i f) :=
    low a i (ff.input_mem_of_pairMember ai) (ff.output_mem_of_pairMember ai) (sel _ _ ai)
  have code : Fn0_d (M := M) T κ f :=
    (fn0_of_function_l K ff).retarget_l fun a i ai =>
      reg.isCardinal.1.transitive a (stat.1 a (ff.input_mem_of_pairMember ai)) i (down _ _ ai)
  obtain ⟨J,ideal⟩ := ns_ideal_exists_l Z κ
  obtain ⟨i,U,_,pos,fiber⟩ := ns_normal_l I C hw wk reg ideal T f
    ((ns_pos_iff_stationary_l ideal T).mpr stat) code (fun a i _ => down a i)
  have st := (ns_pos_iff_stationary_l ideal U).mp pos
  obtain ⟨a,ha,_⟩ := st.2 κ (oc_self_club_l reg.isLimitOrdinal)
  refine ⟨i,U,ff.output_mem_of_pairMember ((fiber a).mp ha).2,st,?_⟩
  intro t h
  obtain ⟨ht,ti⟩ := (fiber t).mp h
  exact ⟨ht,sel _ _ ti⟩

theorem high_value (lad : Ladder C ω κ S F) (bk : M.mem b κ) :
    ∃ n i, M.mem n ω ∧ M.mem i κ ∧ M.mem b i ∧ StationaryValue (M := M) κ S F n i := by
  obtainₛ T, ht := ⟪a ∈ S | b ∈ a⟫
  have stat : Oc_stationary_d (M := M) κ T := by
    refine ⟨fun a ha => lad.stationary.1 a ((ht a).mp ha).1,?_⟩
    intro A ca
    obtain ⟨B,cb,hb⟩ := oc_tail_club_l K reg.isLimitOrdinal bk
    obtain ⟨D,cd,hd⟩ := oc_inter_club_l I Z hw wk reg ca cb
    obtain ⟨a,as',ad⟩ := lad.stationary.2 D cd
    obtain ⟨aa,ab⟩ := (hd a).mp ad
    exact ⟨a,(ht a).mpr ⟨as',((hb a).mp ab).2⟩,aa⟩
  let φ : BinarySchema 2 := {code := closedₛ choiceAt_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => b),fun _ => b⟩
  have read a m : φ.denote ρ a m ↔ ChoiceAt (M := M) F b a m := readₛ choiceAt_sat_l Z.1 ..
  obtain ⟨n,U,nw,su,un⟩ := press C hw wk reg stat φ ρ (B := ω) (by
    intro a ha
    obtain ⟨as',ba⟩ := (ht a).mp ha
    obtain ⟨f,af⟩ := lad.covers a as'
    obtain ⟨m,mw,i,_,bi,mi⟩ := (lad.sequence _ _ af).2 b ba
    exact ⟨m,mw,(read a m).mpr ⟨i,bi,f,af,mi⟩⟩)
    (fun a m ha mw _ => (reg.isCardinal.1.mem (stat.1 _ ha)).transitive _
      (lad.above a ((ht a).mp ha).1) _ mw)
  let ψ : BinarySchema 3 :=
    {code := closedₛ aboveAt_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let τ : Env M 3 := ⟨Fin.cases F (Fin.cases n (fun _ => b)),fun _ => b⟩
  have rd a i : ψ.denote τ a i ↔ AboveAt (M := M) F n b a i := readₛ aboveAt_sat_l Z.1 ..
  have low a i (ai : Value (M := M) F n a i) : M.mem i a := by
    obtain ⟨f,af,ni⟩ := ai
    exact ((lad.sequence a f af).1.bound_l ni).2
  obtain ⟨i,V,ik,sv,vi⟩ := press C hw wk reg su ψ τ (B := κ) (by
    intro a ha
    obtain ⟨i,bi,v⟩ := (read a n).mp (un a ha).2
    exact ⟨i,reg.isCardinal.1.transitive _ (su.1 _ ha) _ (low _ _ v),(rd _ _).mpr ⟨bi,v⟩⟩)
    (fun a i _ _ ai => low _ _ ((rd a i).mp ai).2)
  obtain ⟨a,av,_⟩ := sv.2 κ (oc_self_club_l reg.isLimitOrdinal)
  refine ⟨n,i,nw,ik,((rd a i).mp (vi _ av).2).1,V,sv,?_⟩
  intro y yv
  obtain ⟨yu,yi⟩ := vi y yv
  exact ⟨((ht y).mp (un y yu).1).1,((rd _ _).mp yi).2⟩

theorem many_values (lad : Ladder C ω κ S F) :
    ∃ n, M.mem n ω ∧ ∀ b, M.mem b κ →
      ∃ i, M.mem i κ ∧ M.mem b i ∧ StationaryValue (M := M) κ S F n i := by
  apply Classical.byContradiction
  intro bad
  let φ : BinarySchema 3 :=
    {code := closedₛ bound_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases S (fun _ => F)),fun _ => κ⟩
  have read m t : φ.denote ρ m t ↔ Bound (M := M) κ S F m t := readₛ bound_sat_l Z.1 ..
  obtain ⟨g,fg,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ω) (Y := κ) (by
    intro m mw
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨m,mw,?_⟩
    intro t tk
    exact Classical.byContradiction fun none =>
      no ⟨t,tk,(read _ _).mpr (fun i ik ti v => none ⟨i,ik,ti,v⟩)⟩)
  obtain ⟨t,tk,bd⟩ := ZF.ord_range_bound_l I Z reg wk
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) fg
  obtain ⟨m,i,mw,ik,ti,v⟩ := high_value C hw wk reg lad tk
  obtain ⟨q,qt,mq⟩ := bd.2.2 m mw
  exact (read _ _).mp (sel _ _ mq) i ik ((reg.isCardinal.1.mem ik).transitive t ti q qt) v

omit hw wk in
theorem index_values {T ζ : M.Domain} (sub : M.MemberSubset T κ)
    (high : Oc_unbounded_d (M := M) κ T) (zk : M.mem ζ κ) :
    ∃ g, M.IsSetInjectionFromTo I g ζ T := by
  obtain ⟨η,card,f,bij⟩ := ZFC.cardinal_rep_l I C T
  have no : ¬ M.mem η κ := by
    intro ek
    obtain ⟨g,rev⟩ := ZF.exists_inverseBijection Z I bij
    obtain ⟨b,bk,bd⟩ := (ZF.small_subset_bounded_l I Z reg sub ek ⟨g,rev.1⟩).exists_bound
    obtain ⟨i,it,bi⟩ := high b bk
    rcases bd i it with eq|ib
    · exact KP.mem_irrefl_d K b (eq ▸ bi)
    · exact KP.mem_irrefl_d K i ((reg.isCardinal.1.mem (sub i it)).transitive _ bi _ ib)
  have le : M.MemberSubset κ η := by
    rcases KP.ordinal_trichotomy_l K card.1 reg.isCardinal.1 with eq|lt|gt
    · exact fun _ h => eq.symm ▸ h
    · exact (no lt).elim
    · exact card.1.transitive _ gt
  obtain ⟨g,inc⟩ := ZF.exists_inclusionInjection Z I
    (fun x xz => le x (reg.isCardinal.1.transitive _ zk _ xz))
  exact ZF.exists_compositionInjection Z I inc bij.1

set_predicate PickSlice / pickSlice_m (κ S F n g t B) in M :=
  ⟪∃ i, rd_entry0_sat_l(t,i,g) ∧
    ∀ a, a ∈ B ↔ a ∈ S ∧ a ∈ κ ∧ Value(F,n,a,i)⟫

/-- The graph `L` really is a ζ-sequence in M, with pairwise disjoint
stationary entries consisting only of points of cofinality ω. -/
theorem split {ζ : M.Domain} (zk : M.mem ζ κ) :
    ∃ L P, M.IsPowerSetOf P κ ∧ Fn0_d (M := M) ζ P L ∧
      (∀ i B, Rd_entry_d (M := M) i B L → Oc_stationary_d (M := M) κ B ∧
        ∀ a, M.mem a B → M.IsCofinality I ω a) ∧
      (∀ i j B D a, Rd_entry_d (M := M) i B L → Rd_entry_d (M := M) j D L →
        M.mem a B → M.mem a D → i = j) := by
  obtain ⟨S,F,lad⟩ := ladders C hw wk reg
  obtain ⟨n,_,many⟩ := many_values C hw wk reg lad
  obtainₛ T, spec := ⟪i ∈ κ | StationaryValue(κ,S,F,n,i)⟫
  obtain ⟨g,inj⟩ := index_values C reg (T := T) (fun i h => ((spec i).mp h).1) (by
    intro b bk
    obtain ⟨i,ik,bi,v⟩ := many b bk
    exact ⟨i,(spec i).mpr ⟨ik,v⟩,bi⟩) zk
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z κ
  let φ : BinarySchema 5 :=
    {code := closedₛ pickSlice_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 1) .newest}
  let ρ : Env M 5 := ⟨fun i => [κ,S,F,n,g].get i,fun _ => κ⟩
  have read t B : φ.denote ρ t B ↔ PickSlice (M := M) κ S F n g t B := readₛ pickSlice_sat_l Z.1 ..
  obtain ⟨L,fn,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ζ) (Y := P) (by
    intro t tz
    obtain ⟨i,_,ti⟩ := inj.1.2.2 t tz
    obtainₛ B, sb := ⟪a ∈ S | a ∈ κ ∧ Value(F,n,a,i)⟫
    exact ⟨B,(pow B).mpr (fun a h => ((sb a).mp h).2.1),(read _ _).mpr ⟨i,ti,sb⟩⟩)
  refine ⟨L,P,pow,fn0_of_function_l K fn,?_,?_⟩
  · intro t B tb
    obtain ⟨i,ti,sb⟩ := (read _ _).mp (sel _ _ tb)
    obtain ⟨U,st,all⟩ := ((spec i).mp (inj.1.output_mem_of_pairMember ti)).2
    refine ⟨⟨fun a h => ((sb a).mp h).2.1,?_⟩,fun a h => lad.cf _ ((sb a).mp h).1⟩
    intro A ca
    obtain ⟨a,au,aa⟩ := st.2 A ca
    exact ⟨a,(sb a).mpr ⟨(all a au).1,st.1 a au,(all a au).2⟩,aa⟩
  · intro t u B D a tb ud ab ad
    obtain ⟨i,ti,sb⟩ := (read _ _).mp (sel _ _ tb)
    obtain ⟨j,uj,sd⟩ := (read _ _).mp (sel _ _ ud)
    obtain ⟨r,ar,ri⟩ := ((sb a).mp ab).2.2
    obtain ⟨q,aq,qj⟩ := ((sd a).mp ad).2.2
    cases lad.unique a r q ar aq
    have fr := fn0_function_l K (lad.sequence _ _ ar).1
    cases fr.1.2 n i j ri qj
    exact inj.2 t u i ti uj

end UltimateL.Slices
