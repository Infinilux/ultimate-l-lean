import UltimateL_WoodinGHDecoderTask
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
open Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- A label convention for a fixed real graph, not a new enumeration.
For each real x, the node carrying the pair (x,f) has collapse value x. -/
def GhLiteralAnchors (w R f g F : M.Domain) : Prop :=
  ∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x F

/-- The native version of the root decoder, with exactly the same formula φ.
A different slice can have a different carrier while using the same root x. -/
def GhNativeRootDecoder (T x : M.Domain) (φ : Formula 1 2) : Prop :=
  ∃ hx : M.mem x T,
    let N := rt_model_l T ⟨⟨x,hx⟩⟩
    let r : N.Domain := ⟨x,hx⟩
    Formula.satisfies (⟨fun _ => r,fun _ => r⟩ : Env N 1) (gh_raw_od_m φ)

theorem gh_literal_anchors_mark {w R f g P T F : M.Domain}
    (real : Baire_d J w R) (choice : Rcc_d J w R) (all : M.MemberSubset R T)
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    (anchors : GhLiteralAnchors (M := M) w R f g F) :
    GhMarked Z w R f g P := by
  intro x a b xr xa br
  obtain ⟨B,_,bb⟩ := wf.function.2.1 b br
  exact (edge a b x B (anchors x a xr xa) bb).trans
    (gh_column_query_iff Z real choice all wf edge bb xr).symm

theorem gh_mark_literal_anchors {w R f g P T F : M.Domain}
    (real : Baire_d J w R) (choice : Rcc_d J w R) (all : M.MemberSubset R T)
    (isolated : ∀ x, M.mem x R → ∃ S, M.mem S T ∧ ∀ z, M.mem z S ↔ z = x)
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    (mark : GhMarked Z w R f g P) :
    GhLiteralAnchors (M := M) w R f g F := by
  intro x a xr xa
  have ar := (real.2 a).mpr (fn0_function_l (ZF.modelsKP Z) xa.1)
  obtain ⟨t,_,at'⟩ := wf.function.2.1 a ar
  obtain ⟨S,st,one⟩ := isolated x xr
  obtain ⟨b,_,bs⟩ := wf.onto S st
  have hit := (gh_marked_reads_real Z real choice all wf edge mark xr xa bs).mpr ((one x).mpr rfl)
  have tx := (one t).mp ((edge a b t S at' bs).mp hit)
  exact tx ▸ at'

theorem gh_jensen_mark_iff_anchors {w R f g P T F S : M.Domain}
    (real : Baire_d J w R) (choice : Rcc_d J w R) (all : M.MemberSubset R T)
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st) :
    GhMarked Z w R f g P ↔ GhLiteralAnchors (M := M) w R f g F := by
  constructor
  · apply gh_mark_literal_anchors Z real choice all _ wf edge
    obtain ⟨β,lim,lev,_,_⟩ := gh_ready_limit Z wf.transitive st ready
    have rud := plain_jensen_limit_rud Z lim lev
    intro x xr
    have xt := all x xr
    obtain ⟨B,bt,one⟩ := rud.exists_l (ZF.modelsKP Z) .pair xt xt xt
    exact ⟨B,bt,fun u => (one u).trans ⟨fun h => h.elim id id, Or.inl⟩⟩
  · exact gh_literal_anchors_mark Z real choice all wf edge

/-- In a DC model a non-well-founded real graph yields a descending sequence;
pack that sequence into the single real forbidden by the chain test. -/
private theorem root_wf_of_no_real_chain_dc {w R f g P : M.Domain} (real : Baire_d J w R)
    (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (test : GhNoRealChain (M := M) w f g R P) : Wf_rel_d R P := by
  apply wf_of_no_desc_l Z dc
  intro F fn bad
  obtain ⟨c,cr,read⟩ := gh_encode_packed_chart Z real idx (fn0_function_l (ZF.modelsKP Z) fn)
  apply test c cr
  intro i j x y iw jw _ _ succ ix jy
  exact bad i j x y succ ((read i x).mpr ⟨iw,ix⟩) ((read j y).mpr ⟨jw,jy⟩)

/-- The family of relations given by the slices can be checked by its native
collapse data, rather than by the quantifier fragments of the decoder. -/
def GhNativeDecoderData (w R f g x E : M.Domain) (φ : Formula 1 2) : Prop :=
  ∃ P T F A S, Wc_map_d R P T F ∧
    (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
    (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) ∧
    GhLiteralAnchors (M := M) w R f g F ∧
    M.MemberSubset A R ∧ Seed (M := M) A R S ∧
    (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧
    GhNativeRootDecoder (M := M) T x φ

/-- Literal root data yields the original decoder, with no switch of φ and
no input of slice readiness at all. Only internal DC is used. -/
theorem gh_trace_of_native_decoder_data {w R f g x E : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (xr : M.mem x R) (sub : M.MemberSubset E R)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (data : GhNativeDecoderData (M := M) w R f g x E φ) :
    Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) := by
  obtain ⟨P,T,F,A,S,wf,read,edge,anchors,ar,seed,⟨st,jr⟩,hx,dec⟩ := data
  have all : M.MemberSubset R T := by
    obtain ⟨p,pair,tc⟩ := seed
    exact wf.transitive R (wf.transitive S st R (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))))
  have choice := gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc
  have cg := gh_forward_congr Z wf edge
  obtain ⟨a,ra,row,ax⟩ := gh_real_row_of_cover Z real choice all wf edge xr
  let p := ghCountedQuery Z real idx read
  let t : p.raw.Domain := ⟨a,ra⟩
  have native := (gh_carrier_read Z p wf cg t ax (gh_raw_od_m φ)).mpr dec
  have test := (gh_collapse_seed_iff Z p wf cg t all).mpr ⟨A,S,ar,seed,st,jr⟩
  refine (gh_trace_real_truth_dc Z real dc idx sub xr φ cl).mpr ⟨P,?_,?_⟩
  · refine ⟨sub,read,gh_no_real_chain Z real idx (wf.well_founded_l (ZF.modelsKP Z)),
      cg,?_,p.hne,t,row,test,native⟩
    intro y yr
    obtain ⟨b,br,hit,_⟩ := gh_real_row_of_cover Z real choice all wf edge yr
    exact ⟨b,br,hit⟩
  · exact gh_literal_anchors_mark Z real choice all wf edge anchors


/-- The original trace has exactly the stated native ingredients when a
genuine pairing index is used (no external ZFC model and no choice
beyond the already available internal DC). -/
theorem gh_trace_native_decoder_iff {w R f g x E : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (xr : M.mem x R) (sub : M.MemberSubset E R)
    (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) ↔
      GhNativeDecoderData (M := M) w R f g x E φ := by
  refine ⟨?_,gh_trace_of_native_decoder_data Z real dc idx xr sub φ cl⟩
  intro truth
  obtain ⟨P,test,mark⟩ := (gh_trace_real_truth_dc Z real dc idx sub xr φ cl).mp truth
  obtain ⟨_,read,no,cg,rows,_,a,row,seedTest,odTest⟩ := test
  obtain ⟨T,F,wf⟩ := wc_map_exists_l Z (root_wf_of_no_real_chain_dc Z real dc idx no)
  have all : M.MemberSubset R T := by
    intro y yr
    obtain ⟨b,_,hit⟩ := rows y yr
    exact (wf.function.bound_l (gh_real_row_value Z wf cg hit)).2
  let p := ghCountedQuery Z real idx read
  obtain ⟨A,S,sb,seed,st,ready⟩ := (gh_collapse_seed_iff Z p wf cg a all).mp seedTest
  have ax := gh_real_row_value Z wf cg row
  have choice := gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc
  refine ⟨P,T,F,A,S,wf,read,fun _ _ _ _ => wf.member_l Z cg,
    (gh_jensen_mark_iff_anchors Z real choice all wf (fun _ _ _ _ => wf.member_l Z cg) st ready).mp mark,
    sb,seed,⟨st,ready⟩,(wf.function.bound_l ax).2,?_⟩
  exact (gh_carrier_read Z p wf cg a ax (gh_raw_od_m φ)).mp odTest

/-- A particular word is enough: the proof does not use ultrafilter
membership of that word or construct a uniform family of root witnesses. -/
theorem gh_decoder_of_native_slice {w R θ f g x P D G n X d Y h : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (chart : GhPointwiseChart Z w R θ P D G)
    (nw : M.mem n w) (xs : Rq_words_d n P X) (dx : M.mem d X)
    (map : Map (M := M) w R h) (sl : GhWordSlice (M := M) R G h d Y)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (data : GhNativeDecoderData (M := M) w R f g x Y φ) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨space,_,_,cols⟩ := chart
  have sub : M.MemberSubset Y R := fun y yy => ((sl y).mp yy).1
  exact ⟨φ,cl,Y,gh_trace_of_native_decoder_data Z real dc idx xr sub φ cl data,
    gh_presented_slice Z real ad dc th map (cols d (gh_words_inside Z space nw xs d dx)) sl⟩

/-- It is enough that coherent root data hold on a large set of actual
word slices. This bypasses the scattered syntactic guards entirely. -/
theorem gh_decoder_of_native_vote {w R θ f g x E P D G X U h : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (chart : GhPointwiseChart Z w R θ P D G)
    (vote : GhActualVote (M := M) w R P G E X U h)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (coherent : GhSliceLarge (M := M) U R G h
      (fun Y => GhNativeDecoderData (M := M) w R f g x Y φ)) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨⟨_,nw,xs⟩,u,_,_,map,_⟩ := vote
  obtain ⟨d,Y,dx,sl,data⟩ := gh_slice_witness Z u coherent
  exact gh_decoder_of_native_slice Z real ad dc th idx xr chart nw xs dx map sl φ cl data

#print axioms gh_trace_native_decoder_iff
#print axioms gh_jensen_mark_iff_anchors
#print axioms gh_trace_of_native_decoder_data
#print axioms gh_decoder_of_native_slice
#print axioms gh_decoder_of_native_vote
end UltimateL.Intro.RankMarker
