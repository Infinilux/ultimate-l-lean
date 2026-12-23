import UltimateL_WoodinGHDecoderTask
import UltimateL_WoodinGHRealNoChain

/-! Transfer the actual no-descending-chain component of the decoder.
An arbitrary fixed packed chain cannot be shared by large slices. To transfer
well-foundedness, only select a descending sequence on the bad slices
(if they are large); no other decoder query is mentioned. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R E Y f g c P X U G h Q x : M.Domain}

def GhPackedDescent (w R f g c Y : M.Domain) : Prop :=
  ∀ i j a b z, M.mem i w → M.mem j w → M.mem a R → M.mem b R →
    M.SuccessorOf j i → GhPackedRow w f g c i a → GhPackedRow w f g c j b →
    GhCodePair w f g b a z → M.mem z Y

theorem gh_no_chain_iff_no_packed (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ z, GhCodePair w f g a b z ∧ M.mem z Y) :
    GhNoRealChain (M := M) w f g R P ↔
      ¬ ∃ c, M.mem c R ∧ GhPackedDescent (M := M) w R f g c Y := by
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  constructor
  · rintro no ⟨c,cr,desc⟩
    apply no c cr
    intro i j a b iw jw ar br suc ra rb
    obtain ⟨z,pair⟩ := gh_codePair_exists Z real.1 idx (rf b br) (rf a ar)
    exact (read b a).mpr ⟨br,ar,z,pair,desc i j a b z iw jw ar br suc ra rb pair⟩
  · intro no c cr desc
    apply no
    refine ⟨c,cr,?_⟩
    intro i j a b z iw jw ar br suc ra rb pair
    obtain ⟨_,_,t,pt,yes⟩ := (read b a).mp (desc i j a b iw jw ar br suc ra rb)
    exact (gh_pair_unique Z idx (rf b br) (rf a ar) pt pair) ▸ yes

theorem gh_no_fixed_descent_vote (real : Baire_d J w R)
    (vote : GhActualVote (M := M) w R Q G E X U h)
    (no : ¬ ∃ c, M.mem c R ∧ GhPackedDescent (M := M) w R f g c E)
    (cr : M.mem c R) :
    ¬ GhSliceLarge (M := M) U R G h (GhPackedDescent (M := M) w R f g c) := by
  rintro large
  obtain ⟨_,_,_,_,map,red⟩ := vote
  apply no
  refine ⟨c,cr,?_⟩
  intro i j a b z iw jw ar br suc ra rb pair
  have zr := (real.2 z).mpr (fn0_function_l K pair.1)
  exact (gh_slice_atom Z map red zr).mpr
    (gh_slice_mono large fun _ t => t i j a b z iw jw ar br suc ra rb pair)

/-- The selector has values in the *same model*. Ambient pointwise
choice does not suffice. Define it only under the bad-large hypothesis. -/
def GhChainSelector (w R f g X U G h : M.Domain) : Prop :=
  GhSliceLarge (M := M) U R G h (fun Y => ∃ c, M.mem c R ∧
    GhPackedDescent (M := M) w R f g c Y) →
    ∃ A H, M.mem A U ∧ M.MemberSubset A X ∧ M.IsSetFunction J H ∧
      ∀ d, M.mem d A → ∃ c, Rd_entry_d d c H ∧ M.mem c R ∧
        ∀ Y, GhWordSlice (M := M) R G h d Y → GhPackedDescent (M := M) w R f g c Y

set_option maxHeartbeats 980000 in
theorem gh_no_chain_vote_of_selector (real : Baire_d J w R) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (vote : GhActualVote (M := M) w R Q G E X U h)
    (no : ¬ ∃ c, M.mem c R ∧ GhPackedDescent (M := M) w R f g c E)
    (sel : GhChainSelector Z w R f g X U G h) :
    GhSliceLarge (M := M) U R G h (fun Y => ¬ ∃ c, M.mem c R ∧
      GhPackedDescent (M := M) w R f g c Y) := by
  have u := vote.2.1
  have cc := vote.2.2.1
  let φ := gh_real_no_chain_t
  let v : Fin 2 → M.Domain := fun k => [f,g].get k
  have eq (d Y) (sl : GhWordSlice (M := M) R G h d Y) :
      Rt_truth_d Y R φ v ↔ ¬ ∃ c, M.mem c R ∧ GhPackedDescent (M := M) w R f g c Y := by
    obtain ⟨B,_,rd⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := Y)
    exact (gh_real_no_chain_truth Z real idx (fun z zy => ((sl z).mp zy).1) rd).trans
      (gh_no_chain_iff_no_packed Z real idx rd)
  by_cases pos : GhSliceLarge (M := M) U R G h (fun Y => Rt_truth_d Y R φ v)
  · obtain ⟨A,au,large⟩ := pos
    exact ⟨A,au,fun d Y da sl => (eq d Y sl).mp (large d Y da sl)⟩
  have bad := (gh_slice_neg Z u φ v).mpr pos
  obtain ⟨A,au,fail⟩ := bad
  have pick := sel ⟨A,au,fun d Y da sl => Classical.byContradiction (fun n =>
    fail d Y da sl ((eq d Y sl).mpr n))⟩
  obtain ⟨B,F,bu,_,fn,read⟩ := pick
  obtain ⟨i,inj,_⟩ := ZF.exists_identityBijection Z J w
  have pool : GhCountedPool (M := M) w w := ⟨i,fn0_of_function_l K inj.1,inj.2⟩
  obtain ⟨C,c,cu,cb,constant⟩ := gh_stable_sequence Z real.1 dc u cc bu pool (F := F)
    (fun d db => by
      obtain ⟨r,dr,rr,_⟩ := read d db
      exact ⟨r,dr,fn0_of_function_l K ((real.2 r).mp rr)⟩) fn.2
  obtain ⟨d,dd⟩ := u.2.1 C cu
  obtain ⟨r,dr,rr,_⟩ := read d (cb d dd)
  obtain rfl := fn.2 d c r (constant d dd) dr
  apply False.elim
  apply gh_no_fixed_descent_vote Z real vote no rr
  refine ⟨C,cu,?_⟩
  intro a Y ac sl
  obtain ⟨t,at',_,yes⟩ := read a (cb a ac)
  obtain rfl := fn.2 a c t (constant a ac) at'
  exact yes Y sl

#print axioms gh_no_chain_iff_no_packed
#print axioms gh_no_fixed_descent_vote
#print axioms gh_no_chain_vote_of_selector
end UltimateL.Intro.RankMarker
