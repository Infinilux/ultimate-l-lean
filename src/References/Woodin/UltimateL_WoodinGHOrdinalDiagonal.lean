import UltimateL_WoodinGHNestedReady
import UltimateL_WoodinGHOrdinalNames
import UltimateL_WoodinGHClubWords
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

/- Diagonalize over only the names of one proper sublevel C. The
chart, its domain of finite words and the relevant prefix of the
prewellorder are in U; no map from R onto U is assumed. -/
set_predicate GhOrdinalNegative / ghOrdinalNegative_m (w f g R b G e P Q H C z) in M :=
  ⟪∃ p ∈ P, ∃ r ∈ R, ∃ a ∈ Q, ∃ y ∈ C, kpair0_sat_l(a,p,r) ∧
    rd_entry0_sat_l(a,y,H) ∧ GhOrdinalPack(w,f,g,R,b,G,e,z,p,r) ∧ ¬ z ∈ y⟫

theorem gh_ordinal_negative_delta {n} (w f g R b G e P Q H C z : Term n) :
    (ghOrdinalNegative_m w f g R b G e P Q H C z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (gh_ordinal_pack_delta ..) (.neg (.mem _ _))))))))

def GhFiniteTable (R b C U w : M.Domain) : Prop :=
  ∃ P H, M.mem P U ∧ Fseq_space_d J w b P ∧ M.mem H U ∧
    (∀ y, M.mem y C → ∃ p, M.mem p P ∧ ∃ r, M.mem r R ∧ ∃ a,
      KPair_d M a p r ∧ Rd_entry_d a y H) ∧
    ∀ a p r y z, KPair_d M a p r → Rd_entry_d a y H → Rd_entry_d a z H → y = z

variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (fn : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d (M:=M) S β U)
    (ru : M.mem R U) (bu : M.mem b U) (cu : M.mem C U)
    (tab : GhFiniteTable Z R b C U w)

include real idx fn onto tr lim lev ru bu cu tab in
set_option maxHeartbeats 2300000 in
theorem gh_ordinal_diagonal
    (gu : M.mem G U) (read : GhPrefixReads (M:=M) R F G b) (sub : M.MemberSubset b η) :
    ∃ D, M.mem D U ∧ M.MemberSubset D R ∧ ¬ M.mem D C := by
  obtain ⟨P,H,pu,space,hu,covers,unique⟩ := tab
  have tu := ja_transitive_l S P₀ tr lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨Q,qu,prod⟩ := gh_club_product Z rud pu ru
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨e,_,ew⟩ := real.1.1.1
  have eu := tu w wu e ew
  have fu := tu R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gv := tu R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  let φ : Delta0UnarySchema 11 := {
    code := closedₛ ghOrdinalNegative_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest
    delta0 := deltaₛ gh_ordinal_negative_delta .. }
  let ρ : Env M 11 := ⟨fun i => [w,f,g,R,b,G,e,P,Q,H,C].get i,fun _ => w⟩
  have vals : ∀ i, M.mem (ρ.bound i) U := Fin.cases wu (Fin.cases fu (Fin.cases gv
    (Fin.cases ru (Fin.cases bu (Fin.cases gu (Fin.cases eu (Fin.cases pu
      (Fin.cases qu (Fin.cases hu (Fin.cases cu (fun i => i.elim0)))))))))))
  obtain ⟨D,du,filter⟩ := plain_jensen_limit_separation Z lim tr lev ru φ ρ vals
  have law z : M.mem z D ↔ M.mem z R ∧ GhOrdinalNegative w f g R b G e P Q H C z := by
    rw [filter]
    simp only [φ,schema_read,ghOrdinalNegative_sat_l Z.1]
    rfl
  refine ⟨D,du,fun z zd => ((law z).mp zd).1,?_⟩
  intro dc
  obtain ⟨p,pp,r,rr,a,apr,ad⟩ := covers D dc
  obtain ⟨n,nw,pf⟩ := (space p).mp pp
  obtain ⟨z,zr,pack⟩ := gh_ordinal_pack_exists Z real idx onto read rr ew sub nw pf
  apply iff_not_self (a := M.mem z D)
  constructor
  · intro zd
    obtain ⟨_,q,_,s,sr,d,_,y,_,dqs,dy,pack',zy⟩ := (law z).mp zd
    obtain ⟨rfl,rfl⟩ := gh_ordinal_pack_unique Z real idx fn read rr sr pack pack'
    obtain rfl := J.unique apr dqs
    obtain rfl := unique _ _ _ _ _ apr ad dy
    exact zy
  · intro nz
    exact (law z).mpr ⟨zr,p,pp,r,rr,a,(prod a).mpr ⟨p,pp,r,rr,apr⟩,D,dc,apr,ad,pack,nz⟩

#print axioms gh_ordinal_diagonal
end UltimateL.Intro.RankMarker
