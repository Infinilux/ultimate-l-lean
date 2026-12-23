import UltimateL_WoodinGHTraceGraph
import UltimateL_WoodinGHFirstOmission

/-! A marked real code cannot belong to its own transitive Jensen carrier:
take the set of all reals b not lying in the subset of the reals named by b.
The set exists *in the carrier* by bounded separation, not by importing
ambient Separation into a Jensen stage. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMarkedAntiEdge / ghMarkedAntiEdge_m (w f g R E b) in M :=
  ⟪∀ a ∈ R, GhCodePair(w,f,g,b,f,a) → ∀ c ∈ E, ¬ GhCodePair(w,f,g,a,b,c)⟫

private theorem pairDelta {n} (w f g x y c : Term n) : (ghCodePair_m w f g x y c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private noncomputable def antiSchema : Delta0UnarySchema 5 where
  code := closedₛ[ghMarkedAntiEdge_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl]
    ghMarkedAntiEdge_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
  delta0 := by
    rw [Definitional.ClosedFormula.erase_of_open]
    exact .forallMem _ (.imp (pairDelta ..) (.forallMem _ (.neg (pairDelta ..))))

variable {w R f g E P S Y τ B G : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g) (choice : Rcc_d J w R)
variable (wf : Wc_map_d R P Y G)
    (edge : ∀ a b u v, Rd_entry_d a u G → Rd_entry_d b v G → (Rd_entry_d a b P ↔ M.mem u v))
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
       ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (mark : GhMarked Z w R f g P)

include real idx choice wf edge read mark in
set_option maxHeartbeats 1600000 in
theorem gh_marked_code_not_in_limit (lim : M.IsLimitOrdinal τ) (trS : M.TransitiveSet S)
    (lev : Ja_d (M := M) S τ Y) (rY : M.mem R Y) : ¬ M.mem E Y := by
  intro eY
  have all := wf.transitive R rY
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  obtain ⟨_,_,wY,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rY
  let ρ : Env M 5 := ⟨fun i => [w,f,g,R,E].get i,fun _ => R⟩
  obtain ⟨D,dY,test⟩ := plain_jensen_limit_separation Z lim trS lev rY antiSchema ρ
    (Fin.cases wY (Fin.cases (all f fr) (Fin.cases (all g gr) (Fin.cases rY (Fin.cases eY (fun i => i.elim0))))))
  have law b : M.mem b D ↔ M.mem b R ∧ GhMarkedAntiEdge (M := M) w f g R E b := by
    refine (test b).trans (and_congr_right fun _ => ?_)
    simp only [schema_read,antiSchema,ghMarkedAntiEdge_sat_l Z.1]
    rfl
  obtain ⟨b,br,bD⟩ := wf.onto D dY
  have bf := fn0_of_function_l K ((real.2 b).mp br)
  obtain ⟨a,pair⟩ := gh_codePair_exists Z real.1 idx bf idx.fst
  have ar := (real.2 a).mpr (fn0_function_l K pair.1)
  have e := gh_marked_reads_real Z real choice all wf edge mark br pair bD
  have neg : M.mem b D ↔ ¬ Rd_entry_d a b P := by
    constructor
    · intro bd ab
      obtain ⟨_,_,c,ac,ce⟩ := (read a b).mp ab
      exact ((law b).mp bd).2 a ar pair c ce ac
    · intro nab
      refine (law b).mpr ⟨br,?_⟩
      intro a' _ h c ce ac
      obtain rfl := gh_pair_unique Z idx bf idx.fst pair h
      exact nab ((read _ _).mpr ⟨ar,br,c,ac,ce⟩)
  exact not_iff_self (e.trans neg).symm

include real idx choice wf edge read mark in
set_option maxHeartbeats 2000000 in
theorem gh_marked_strict_above_level (sY : M.mem S Y) (rS : M.mem R S)
    (ready : GhReadyAt (M := M) S Y sY) (sTrans : M.TransitiveSet S)
    (er : M.MemberSubset E R) (bY : M.mem B Y) :
    WadgeStrict w R B E := by
  obtain ⟨τ,lim,lev,_,_⟩ := gh_ready_limit Z wf.transitive sY ready
  have rY := wf.transitive S sY R rS
  have all := wf.transitive R rY
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  constructor
  · obtain ⟨b,bReal,bB⟩ := wf.onto B bY
    obtain ⟨Q,sec,red⟩ := gh_pair_section_reduces Z real idx bReal read
    apply reduces_trans Z real _ red
    obtain ⟨h,m,hit⟩ := gh_pair_map Z real idx fr
    exact ⟨h,m,fun y yr u _ yu => ((gh_marked_reads_real Z real choice all wf edge mark yr
      (hit y u yu) bB).symm.trans (sec u).symm)⟩
  · rintro ⟨h,map,eqn⟩
    obtain ⟨_,_,wY,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rY
    obtain ⟨b,basis,carries⟩ := gh_basis_of_native Z real wf.transitive sY rS wY ready.2.2
    have wb := basis.reals.1.eq_l Z.1 real.1
    have fi : Fseq_space_d J w w b.T := wb ▸ basis.finite
    have cont := (gh_continuous_iff_prefix_map Z real fi).mpr map
    obtain ⟨D,dY,pre⟩ := gh_limit_continuous_preimage Z lim sTrans lev rY bY carries basis cont
    have id : D = E := by
      apply Z.1.eq_of_same_members
      intro z
      constructor
      · intro zd
        obtain ⟨zr,y,zy,yb⟩ := (pre z).mp zd
        exact (eqn z zr y (cont.1.output_mem_of_pairMember zy) zy).mpr yb
      · intro ze
        obtain ⟨y,yr,zy⟩ := cont.1.2.2 z (er z ze)
        exact (pre z).mpr ⟨er z ze,y,zy,(eqn z (er z ze) y yr zy).mp ze⟩
    exact gh_marked_code_not_in_limit Z real idx choice wf edge read mark lim sTrans lev rY (id ▸ dY)

include real idx choice wf edge read mark in
/-- If a marked solution has at most the first omitted signed degree, every
real set in its own carrier must be presented. In particular its seed cannot
be a nonpresented real set. This does not restrict the seed of a *different*
solution, an essential distinction in the decoder task. -/
theorem gh_first_degree_code_carrier {I θ D : M.Domain} (fi : Fseq_space_d J w w I)
    (dr : M.MemberSubset D R) (er : M.MemberSubset E R)
    (first : ∀ V, M.MemberSubset V R → (GhPresented Z w R θ V ↔ ¬ GhSignedReducible Z R I D V))
    (low : GhSignedReducible Z R I E D)
    (sY : M.mem S Y) (rS : M.mem R S)
    (ready : GhReadyAt (M := M) S Y sY) (sTrans : M.TransitiveSet S)
    (br : M.MemberSubset B R) (bY : M.mem B Y) : GhPresented Z w R θ B := by
  apply (first B br).mpr
  intro db
  have strict := gh_marked_strict_above_level Z real idx choice wf edge read mark sY rS ready sTrans er bY
  apply gh_not_reverse_of_wadge_strict Z real fi er strict
  apply (gh_signed_iff_either_reduces Z real fi er).mpr
  exact either_reduces_trans Z real ((gh_signed_iff_either_reduces Z real fi er).mp low)
    ((gh_signed_iff_either_reduces Z real fi dr).mp db)

include real idx choice in
theorem gh_native_marked_strict_parameter {x : M.Domain}
    (code : GhSelectedCode (M := M) w R f g x E P) (mark : GhMarked Z w R f g P) :
    ∃ Y G A S, Wc_map_d R P Y G ∧ M.MemberSubset A R ∧ Seed (M := M) A R S ∧
      (∃ sY : M.mem S Y, GhReadyAt (M := M) S Y sY) ∧ DefinedOn (M := M) Y x ∧
      WadgeStrict w R A E ∧ ∀ B, M.mem B Y → WadgeStrict w R B E := by
  obtain ⟨er,read,Y,G,A,S,wf,edge,ar,seed,df,sY,rd⟩ := code
  obtain ⟨p,pa,tc⟩ := seed
  have rS := tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have aY := wf.transitive S sY A (tc.1 p tc.2.1 A ((pa A).mpr (.inl rfl)))
  have strict B (by' : M.mem B Y) := gh_marked_strict_above_level Z real idx choice wf edge read mark
    sY rS rd tc.1 er by'
  exact ⟨Y,G,A,S,wf,ar,⟨p,pa,tc⟩,⟨sY,rd⟩,df,strict A aY,strict⟩

#print axioms gh_first_degree_code_carrier
#print axioms gh_native_marked_strict_parameter
#print axioms gh_marked_strict_above_level
#print axioms gh_marked_code_not_in_limit
end UltimateL.Intro.RankMarker
