import UltimateL_WoodinGHVoteFragment
import UltimateL_WoodinGHVoteChartedBoundary

/-! A single outstanding input for the decoder route to the
strict inclusion used in §§3.8–3.9. The three named propositions
below are goals or sufficient inputs, not assumed axioms.
The two routes to a witness are alternatives. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable {I : M.Domain}

/-- The direct local goal. The new solution need not equal E.
Even the formula of the decoder may be changed. -/
def GhDecoderWitness (w R θ : M.Domain) (v : Fin 3 → M.Domain) : Prop :=
  ∃ (φ : Formula 1 2) (cl : φ.FreeClosed) (Y : M.Domain),
    Rt_truth_d Y R (ghTraceReal φ cl) v ∧ GhPresented Z w R θ Y

/-- At an actual coding index in a DC model, the local witness asks exactly for
an internally presented marked graph. In particular, changing the decoder
formula cannot remove the graph conditions shared by all such formulas. -/
theorem gh_decoder_witness_graph {w R θ x f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g) (xr : M.mem x R) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) ↔
      ∃ (φ : Formula 1 2) (_ : φ.FreeClosed) (Y : M.Domain),
        GhTraceGraph Z w R f g x Y φ ∧ GhPresented Z w R θ Y := by
  constructor
  · rintro ⟨φ,cl,Y,pass,pres⟩
    have sub : M.MemberSubset Y R := by
      obtain ⟨_,_,_,_,_,_,read⟩ := pres
      exact fun y hy => ((read y).mp hy).1
    exact ⟨φ,cl,Y,(gh_trace_real_truth_dc Z real dc idx sub xr φ cl).mp pass,pres⟩
  · rintro ⟨φ,cl,Y,graph,pres⟩
    have sub : M.MemberSubset Y R := by
      obtain ⟨_,_,_,_,_,_,read⟩ := pres
      exact fun y hy => ((read y).mp hy).1
    exact ⟨φ,cl,Y,(gh_trace_real_truth_dc Z real dc idx sub xr φ cl).mpr graph,pres⟩

/-- The slice route. Only one chart and one actual vote are needed. -/
def GhDecoderVote (w R θ I E : M.Domain) (v : Fin 3 → M.Domain) : Prop :=
  ∃ P D G X U f, M.mem P θ ∧ GhPointwiseChart Z w R θ P D G ∧
    GhActualVote (M := M) w R P G E X U f ∧
    GhVoteReady (M := M) E R (GhFragmentedQuery I X U R G f)
      (ghTraceReal decode decode_closed) v

/-- The covered route. A measure cover alone does not supply a
projection tree. The projected solution may differ from E. -/
def GhDecoderTree (w R θ : M.Domain) (v : Fin 3 → M.Domain) : Prop :=
  ∃ P Y, M.mem P θ ∧ GhMeasureCover Z w R P ∧ M.MemberSubset Y R ∧
    GhOrdinaryProjection Z w P Y ∧ Rt_truth_d Y R (ghTraceReal decode decode_closed) v

include real ad dc in
theorem gh_decoder_of_vote_or_tree (th : Theta J R θ) (idx : Fseq_space_d J w w I)
    (v : Fin 3 → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (yes : Rt_truth_d E R (ghTraceReal decode decode_closed) v)
    (route : GhDecoderVote Z w R θ I E v ∨ GhDecoderTree Z w R θ v) :
    GhDecoderWitness Z w R θ v := by
  rcases route with ⟨_,_,_,_,_,_,_,chart,vote,ready⟩|⟨P,Y,pt,cov,yr,proj,sol⟩
  · obtain ⟨Y,pres,sol⟩ := gh_solution_of_fragments Z real ad dc th idx chart vote
      (ghTraceReal decode decode_closed) v vr yes ready
    exact ⟨decode,decode_closed,Y,sol,pres⟩
  obtain ⟨_,_,_,pair,space,tree,test⟩ := proj
  exact ⟨decode,decode_closed,Y,sol,gh_wilson_tree Z dc real ad th pt pair space cov yr tree test⟩

/-- Open sufficient statement. A proof may bypass both specific
constructions above by giving the local witness directly. -/
def GhDecoderTask : Prop :=
  ∀ (M : Structure.{0}) (Z : M.Models ZF) (w R θ A S I E : M.Domain)
    (v : Fin 3 → M.Domain),
    let J₀ := kp_pair_l (ZF.modelsKP Z)
    Baire_d J₀ w R → AD_d J₀ → Dc_d J₀ w → Theta J₀ R θ →
    M.MemberSubset A R → Seed (M := M) A R S → (∀ y, La_d S y) →
    Fseq_space_d J₀ w w I → GhDegreeMinimum Z R I →
    (∀ i, M.mem (v i) R ∧ Od_d (v i)) → M.MemberSubset E R →
    Rt_truth_d E R (ghTraceReal decode decode_closed) v →
      GhDecoderWitness Z w R θ v

theorem gh_separation_of_decoder_task (task : GhDecoderTask) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_separation_of_no_vote_barrier
  rintro ⟨M,Z,w,R,θ,hr,had,hd,th,⟨A,S,I,sub,seed,all,idx,mn⟩,
    ⟨v,vr,⟨E,er,yes⟩,miss⟩,_⟩
  obtain ⟨φ,cl,Y,pass,pres⟩ :=
    task M Z w R θ A S I E v hr had hd th sub seed all idx mn vr er yes
  exact miss φ cl Y pass pres

/-- In a DC model a non-well-founded real graph yields a descending sequence;
pack that sequence into the single real forbidden by the chain test. -/
theorem gh_wf_of_no_real_chain_dc {w R f g P : M.Domain} (real : Baire_d J w R)
    (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (test : GhNoRealChain (M := M) w f g R P) : Wf_rel_d R P := by
  apply wf_of_no_desc_l Z dc
  intro F fn bad
  obtain ⟨c,cr,read⟩ := gh_encode_packed_chart Z real idx (fn0_function_l (ZF.modelsKP Z) fn)
  apply test c cr
  intro i j x y iw jw _ _ succ ix jy
  exact bad i j x y succ ((read i x).mpr ⟨iw,ix⟩) ((read j y).mpr ⟨jw,jy⟩)

/-- Recover the genuine collapse and its ready seed internally, without
passing the marked graph up to any outer model of choice. -/
theorem gh_code_of_graph_test_dc {w R f g x E P : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (test : GhGraphTest Z w R f g x E P φ) :
    GhSelectedCode (M := M) w R f g x E P := by
  obtain ⟨sub,read,no,cg,rows,_,a,row,seedTest,odTest⟩ := test
  obtain ⟨Y,F,wf⟩ := wc_map_exists_l Z (gh_wf_of_no_real_chain_dc Z real dc idx no)
  have all : M.MemberSubset R Y := by
    intro y yr
    obtain ⟨b,_,hit⟩ := rows y yr
    exact (wf.function.bound_l (gh_real_row_value Z wf cg hit)).2
  let p := ghCountedQuery Z real idx read
  obtain ⟨A,S,sa,seed,sy,ready⟩ := (gh_collapse_seed_iff Z p wf cg a all).mp seedTest
  have ax := gh_real_row_value Z wf cg row
  have law := (gh_collapse_defined_iff Z p wf cg a ax).mp
    ((rawDefinedAt_iff_some_hc_sentence Z p.hne a).mpr ⟨φ,cl,odTest⟩)
  exact ⟨sub,read,Y,F,A,S,wf,fun _ _ _ _ => wf.member_l Z cg,sa,seed,law,sy,ready⟩

/-- Structural version of the indexed task's conclusion. No formula needs to
be guessed: a genuinely collapsed marked code supplies the formula. -/
theorem gh_decoder_witness_code {w R θ x f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g) (xr : M.mem x R) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) ↔
      ∃ E P, GhPresented Z w R θ E ∧ GhSelectedCode (M := M) w R f g x E P ∧
        GhMarked Z w R f g P := by
  rw [gh_decoder_witness_graph Z real dc idx xr]
  constructor
  · rintro ⟨_,cl,E,⟨P,test,mark⟩,presented⟩
    exact ⟨E,P,presented,gh_code_of_graph_test_dc Z real dc idx cl test,mark⟩
  · rintro ⟨E,P,presented,code,mark⟩
    obtain ⟨φ,cl,test⟩ := gh_graph_test_of_code Z real idx (gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc) xr code
    exact ⟨φ,cl,E,⟨P,test,mark⟩,presented⟩

#print axioms gh_wf_of_no_real_chain_dc
#print axioms gh_code_of_graph_test_dc
#print axioms gh_decoder_witness_code

/-- Only genuine HC coding indices, not arbitrary triples of OD reals, are
needed on the reflected counterexample. The input graph is automatic under DC. -/
def GhIndexedDecoderTask : Prop :=
  ∀ (M : Structure.{0}) (Z : M.Models ZF) (w R θ A S I x f g : M.Domain),
    let J₀ := kp_pair_l (ZF.modelsKP Z)
    Baire_d J₀ w R → AD_d J₀ → Dc_d J₀ w → Theta J₀ R θ →
    M.MemberSubset A R → Seed (M := M) A R S → (∀ y, La_d S y) →
    Fseq_space_d J₀ w w I → GhDegreeMinimum Z R I →
    (∀ j : Fin 3, M.mem ([x,f,g].get j) R ∧ Od_d ([x,f,g].get j)) →
    Kc_index_d J₀ w f g →
    ∃ (φ : Formula 1 2) (_ : φ.FreeClosed) (Y : M.Domain),
      GhTraceGraph Z w R f g x Y φ ∧ GhPresented Z w R θ Y

theorem gh_indexed_decoder_of_task (task : GhDecoderTask) : GhIndexedDecoderTask := by
  intro M Z w R θ A S I x f g J₀ real ad dc th sub seed all space mn vr idx
  have xr : M.mem x R := (vr 0).1
  obtain ⟨E,er,pass⟩ := gh_fixed_internal_dc Z real dc idx sub seed all xr (vr 0).2
  exact (gh_decoder_witness_graph Z real dc idx xr).mp
    (task M Z w R θ A S I E (fun j => [x,f,g].get j)
      real ad dc th sub seed all space mn vr er pass)

set_option maxHeartbeats 3000000 in
theorem gh_separation_of_indexed_decoder (task : GhIndexedDecoderTask) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_separation_of_no_unpresented_tests
  rintro ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,_,_,_,v,r,P,low,read,_,ne,up,θ,th,all⟩
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D t.transitive
  let L := relativeModel D S
  let U := t.real D
  let HZ := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨sub,ub⟩ := (top A).mp ag
  have ad := gh_trace_ad V C cnt u.woodins tr real sub ub t
  have dc := gh_relative_dc C real sub t _ up.1
  obtain ⟨x,xp⟩ := ne
  obtain ⟨f,g,idx⟩ := kc_index_exists_l (ZFC.models_zf_l k) low.1
  have xr := ((read x).mp xp).1
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) low
  let i := ghHodIncl B
  let inc : FullMap (d.model HZ) (hod_model_l B) := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  have mid := idx.image_l (ZFC.models_zf_l k) HZ inc.map inc.inj inc.full low.1
  have high := mid.image_l HZ B i.map i.inj i.full lower.1
  have lift (z : (d.model HZ).Domain) (zr : (d.model HZ).mem z r) : L.mem z.val.val U :=
    real_image B i.inj i.full HZ lower up (x := z.val) zr
  have vr : ∀ j : Fin 3, L.mem ([x.val.val,f.val.val,g.val.val].get j) U ∧
      Od_d (M := L) ([x.val.val,f.val.val,g.val.val].get j) :=
    Fin.cases ⟨lift x xr, hod_od_l x.val.property⟩ (Fin.cases
      ⟨lift f ((low.2 f).mpr (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l k)) idx.fst)),
        hod_od_l f.val.property⟩ (Fin.cases
      ⟨lift g ((low.2 g).mpr (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l k)) idx.snd)),
        hod_od_l g.val.property⟩ (fun j => j.elim0)))
  let a : L.Domain := ⟨A,t.contains_left D⟩
  obtain ⟨s,hs⟩ := seed_exists B a U
  have complete : ∀ y : L.Domain, La_d s y := by
    have eqs : s.val = S := (hs.image D B (la_inner_l D t.transitive)).unique D t
    have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eqs
    rw [id]
    exact la_model_all_l D t.transitive
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP B)) B up.1 v.val.val
  have mn := gh_minimum_in_of_trace C cnt u.woodins tr real sub ub t _ I up space
  have graph := task L B v.val.val U θ a s I x.val.val f.val.val g.val.val up ad dc th
    (fun y hy => sub y.val hy) hs complete space mn vr high
  obtain ⟨φ,cl,Y,pass,pres⟩ := (gh_decoder_witness_graph B up dc high (lift x xr)).mpr graph
  exact (all x xp f g idx).2 φ cl Y pass pres

#print axioms gh_indexed_decoder_of_task
#print axioms gh_separation_of_indexed_decoder

#print axioms gh_decoder_witness_graph
#print axioms gh_decoder_of_vote_or_tree
#print axioms gh_separation_of_decoder_task
end UltimateL.Intro.RankMarker
