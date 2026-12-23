import UltimateL_WoodinGHGraphTest
import UltimateL_WoodinGHVoteChartAtoms

/-! A literal subset of Baire space and its complement, bundled in one
real-named transitive carrier, can both be read positively from the carrier's
membership graph. The same single countable table of digit names works for
every real and every column. In particular the literal interpretation does
not require taking the complement of an existential real projection. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The implication tests only syntactic digits on the left. The sole
occurrence of the possibly complicated carrier edge P is positive. -/
def GhPositiveDigits (w f g D P x c : M.Domain) : Prop :=
  ∀ n, M.mem n w → ∀ i k a, Rd_entry_d n i f → Rd_entry_d n k g →
    Rd_entry_d i k x → Rd_entry_d n a D → Rd_entry_d a c P

set_predicate GhPairName / ghPairName_m (f g F n a) in M using Z.1 :=
  ⟪∃ i k p, rd_entry0_sat_l(n,i,f) ∧ rd_entry0_sat_l(n,k,g) ∧
    kpair0_sat_l(p,i,k) ∧ rd_entry0_sat_l(a,p,F)⟫

variable {w R f g F P T : M.Domain}

include Z in
theorem gh_positive_digit_names (real : Baire_d J w R) (choice : Rcc_d J w R)
    (idx : Kc_index_d J w f g) (all : M.MemberSubset R T) (wf : Wc_map_d R P T F) :
    ∃ D, Fn0_d w R D ∧ ∀ n i k a, Rd_entry_d n i f → Rd_entry_d n k g →
      Rd_entry_d n a D → ∃ p, KPair_d M p i k ∧ Rd_entry_d a p F := by
  obtainₛ U,un := ⟪w ∪ R⟫
  obtainₛ A,_rel,read := ⟪n,a ∈ U | GhPairName(f,g,F,n,a)⟫ using J
  have total n (nw : M.mem n w) : ∃ a, M.mem a R ∧ Rd_entry_d n a A := by
    obtain ⟨i,iw,ni⟩ := idx.fst.2.1 n nw
    obtain ⟨k,kw,nk⟩ := idx.snd.2.1 n nw
    obtainₛ x,xf,law := ⟪w ↦ k⟫ using J via kw
    have xr := (real.2 x).mpr xf
    obtain ⟨p,pik,px⟩ := (law i k).mpr ⟨iw,rfl⟩
    obtain ⟨a,ar,ap⟩ := wf.onto p (wf.transitive x (all x xr) p px)
    exact ⟨a,ar,(read n a).mpr ⟨(un n).mpr (.inl nw),(un a).mpr (.inr ar),i,k,p,ni,nk,pik,ap⟩⟩
  obtain ⟨D,fn,chosen⟩ := choice w A (fun _ h => h) total
  refine ⟨D,fn0_of_function_l K fn,?_⟩
  intro n i k a ni nk na
  obtain ⟨_,_,i',k',p,ni',nk',pik,ap⟩ := (read n a).mp (chosen n a na)
  obtain rfl := (fn0_function_l K idx.fst).1.2 n i i' ni ni'
  obtain rfl := (fn0_function_l K idx.snd).1.2 n k k' nk nk'
  exact ⟨p,pik,ap⟩

include Z in
theorem gh_positive_digit_column (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    {D E e x : M.Domain} (digits : Fn0_d w R D)
    (names : ∀ n i k a, Rd_entry_d n i f → Rd_entry_d n k g →
      Rd_entry_d n a D → ∃ p, KPair_d M p i k ∧ Rd_entry_d a p F)
    (er : M.MemberSubset E R) (named : Rd_entry_d e E F) (xr : M.mem x R) :
    M.mem x E ↔ ∃ c, M.mem c R ∧ Rd_entry_d c e P ∧ GhPositiveDigits (M:=M) w f g D P x c := by
  constructor
  · intro hit
    obtain ⟨c,cr,cx⟩ := wf.onto x (wf.transitive E (wf.function.bound_l named).2 x hit)
    refine ⟨c,cr,(edge c e x E cx named).mpr hit,?_⟩
    intro n _ i k a ni nk ik na
    obtain ⟨p,pik,ap⟩ := names n i k a ni nk na
    obtain ⟨p',pik',px⟩ := ik
    exact (edge a c p x ap cx).mpr (kpair_unique_l M Z.1 pik' pik ▸ px)
  · rintro ⟨c,cr,ce,read⟩
    obtain ⟨y,_,cy⟩ := wf.function.2.1 c cr
    have hit := (edge c e y E cy named).mp ce
    have yf := (real.2 y).mp (er y hit)
    have xf := (real.2 x).mp xr
    have forward i k (ik : Rd_entry_d i k x) : Rd_entry_d i k y := by
      obtain ⟨iw,kw⟩ := (fn0_of_function_l K xf).bound_l ik
      obtain ⟨n,code⟩ := oc_pair_exists_l J Z ((real.1.isOrdinal K).mem iw) ((real.1.isOrdinal K).mem kw)
      have nw := oc_pair_natural_l J Z real.1 iw kw code
      obtain ⟨ni,nk⟩ := (idx.read n i k).mpr ⟨iw,kw,code⟩
      obtain ⟨a,_,na⟩ := digits.2.1 n nw
      obtain ⟨p,pik,ap⟩ := names n i k a ni nk na
      exact ⟨p,pik,(edge a c p y ap cy).mp (read n nw i k a ni nk ik na)⟩
    have eq : x = y := xf.1.1.eq_of_pairMember_iff Z.1 yf.1.1 fun i k => by
      refine ⟨forward i k,?_⟩
      intro ik
      obtain ⟨l,_,il⟩ := xf.2.2 i (yf.input_mem_of_pairMember ik)
      exact yf.1.2 i l k (forward i l il) ik ▸ il
    exact eq ▸ hit

include Z in
theorem gh_positive_digit_dual (real : Baire_d J w R) (choice : Rcc_d J w R)
    (idx : Kc_index_d J w f g) (wf : Wc_map_d R P T F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    {E N : M.Domain} (et : M.mem E T) (nt : M.mem N T) (er : M.MemberSubset E R)
    (comp : ∀ x, M.mem x N ↔ M.mem x R ∧ ¬ M.mem x E) :
    ∃ D e ne, Fn0_d w R D ∧ M.mem e R ∧ M.mem ne R ∧
      ∀ x, M.mem x R →
        (M.mem x E ↔ ∃ c, M.mem c R ∧ Rd_entry_d c e P ∧ GhPositiveDigits (M:=M) w f g D P x c) ∧
        (¬ M.mem x E ↔ ∃ c, M.mem c R ∧ Rd_entry_d c ne P ∧ GhPositiveDigits (M:=M) w f g D P x c) := by
  have all : M.MemberSubset R T := by
    intro x xr
    by_cases h : M.mem x E
    · exact wf.transitive E et x h
    · exact wf.transitive N nt x ((comp x).mpr ⟨xr,h⟩)
  obtain ⟨D,dig,names⟩ := gh_positive_digit_names Z real choice idx all wf
  obtain ⟨e,ere,en⟩ := wf.onto E et
  obtain ⟨ne,nre,nn⟩ := wf.onto N nt
  refine ⟨D,e,ne,dig,ere,nre,?_⟩
  intro x xr
  refine ⟨gh_positive_digit_column Z real idx wf edge dig names er en xr,?_⟩
  exact ((comp x).trans (and_iff_right xr)).symm.trans
    (gh_positive_digit_column Z real idx wf edge dig names (fun t tn => ((comp t).mp tn).1) nn xr)

#print axioms gh_positive_digit_names
#print axioms gh_positive_digit_dual
end UltimateL.Intro.RankMarker
