import UltimateL_LevyChain
import YesMetaZFC.SetTheory.Pmax.Prep.LevyCardinals

/-! # Small positive witnesses for countably many generic queries

Given any ground row of sets of conditions, each positive answer by
the generic has a witness below a single ground rank less than δ.
The proof for the finite collapse chooses maximal antichains and does
not assume that the whole filter is captured by a small subforcing.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U Y F V : M.Domain} {G : M.Domain → Prop}

/-- Every member of the ground sequence is a dense set. -/
def DenseRows (P U F : M.Domain) : Prop :=
  ∀ n D, Rd_entry_d (M:=M) n D F →
    M.MemberSubset D P ∧ ∀ p, M.mem p P → ∃ q, M.mem q D ∧ Below_d M P U P q p

/-- Simultaneous rank bound for the choices actually hit by G.
The bound may depend on the row and the generic. -/
def BoundedHits (w δ P U : M.Domain) (G : M.Domain → Prop) : Prop :=
  ∀ F Y, M.IsSetFunctionFromTo I F w Y → DenseRows (M:=M) P U F →
    ∃ β W, M.mem β δ ∧ V_d I β W ∧
      ∀ n D, Rd_entry_d (M:=M) n D F → ∃ p, G p ∧ M.mem p D ∧ M.mem p W

set_predicate Selects / selects_m (P U F n A) in M :=
  ⟪∃ D, rd_entry0_sat_l(n,D,F) ∧ A ⊆ D ∧ ∀ p ∈ D, ∃ q ∈ A, cmp_sat_l(P,U,P,p,q)⟫

include C in
theorem hits_selection (ord : Cond_order_d M P U P) (g : Generic_d M P U P G)
    {S A : M.Domain} (sp : M.MemberSubset S P)
    (dense : ∀ p, M.mem p P → ∃ q, M.mem q S ∧ Below_d M P U P q p)
    (sub : M.MemberSubset A S)
    (maxi : ∀ p, M.mem p S → ∃ q, M.mem q A ∧ Cmp_d M P U P p q) :
    ∃ p, G p ∧ M.mem p A := by
  obtainₛ E, he := ⟪r ∈ P | ∃ q ∈ A, entry_sat_l(r,q,U)⟫
  obtain ⟨p,gp⟩ := g.inhabited
  have d : Dense_d M P U P (fun r => M.mem r E) p := by
    intro t ht
    obtain ⟨q,qs,qt⟩ := dense t ht.1
    obtain ⟨a,ha,r,rq,ra⟩ := maxi q qs
    exact ⟨r,below_trans_l ord ht.1 rq qt,(he r).mpr ⟨rq.1,a,ha,ra⟩⟩
  obtain ⟨r,gr,m⟩ := g.meets _ gp E d
  obtain ⟨_,a,ha,ra⟩ := (he r).mp m
  exact ⟨a,g.upward r a gr (sp a (sub a ha)) ra,ha⟩

/-- The actual bounded-hit argument needs regularity and a ground
chain-condition bound, not any embedding characterization of the height. -/
theorem bounded_hits_of_chain (hw : M.IsOmega w) (wδ : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (rank : V_d I δ V)
    (ord : Cond_order_d M P U P) (sub : M.MemberSubset P V)
    (cc : ∀ A, Antichain_d M P U P A → M.CardinalLess I A δ)
    (g : Generic_d M P U P G) : BoundedHits C w δ P U G := by
  intro F Y fn rows
  let ρ : Env M 3 := ⟨fun i => [P,U,F].get i,fun _ => P⟩
  let φ : BinarySchema 3 := {code := closedₛ
    (selects_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)}
  have read n A : φ.denote ρ n A ↔ Selects (M:=M) P U F n A := by
    exact selects_sat_l Z.1 ((ρ.push n).push A) (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
  obtain ⟨T,tf,law⟩ := ZFC.uniformize_formula_l I C φ ρ (X:=w) (Y:=V) (by
    intro n hn
    obtain ⟨D,_,nD⟩ := fn.2.2 n hn
    obtain ⟨A,AD,anti,maxi⟩ := antichain_subset_l C ord D
    have small := lcoll_small_sub_v_eta_l C hw wδ reg rank
      (fun p hp => sub _ (anti.1 p hp).1) (cc A anti)
    exact ⟨A,small,(read _ _).mpr ⟨D,nD,AD,fun p hp =>
      maxi p hp ((rows n D nD).1 _ hp)
        (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ (rows n D nD).1 _ hp))⟩⟩)
  obtain ⟨id,hid⟩ := ZF.exists_identityBijection Z I w
  obtain ⟨β,W,hβ,rW,bound⟩ := ZF.v_small_range_l Z reg wδ ⟨id,hid.1⟩ rank tf
  refine ⟨β,W,hβ,rW,fun n D nD => ?_⟩
  obtain ⟨A,aw,nA⟩ := bound.2.2 n (fn.input_mem_of_pairMember nD)
  obtain ⟨D',nD',ad,maxi⟩ := (read _ _).mp (law n A nA)
  have eqd := fn.1.2 n D' D nD' nD
  subst D'
  obtain ⟨p,gp,pa⟩ := hits_selection C ord g (rows n D nD).1 (rows n D nD).2 ad maxi
  exact ⟨p,gp,ad _ pa,v_transitive_l I rW A aw p pa⟩

theorem Levy.bounded_hits (hw : M.IsOmega w) (l : Levy Z w δ K P U) (wd : Woodin_d I δ)
    (rank : V_d I δ V) (g : Generic_d M P U P G) : BoundedHits C w δ P U G := by
  obtain ⟨sub,_,cc⟩ := Levy.bounds C hw l wd rank
  obtain ⟨w',_,hw',wδ,reg,_,_,_⟩ := wd
  exact bounded_hits_of_chain C hw (hw'.eq_l Z.1 hw ▸ wδ) reg rank (Levy.poset Z l) sub cc g

#print axioms bounded_hits_of_chain

/-- The corresponding fact for Q<δ is not an appeal to the δ-chain
condition. The countable tower's capture theorem first chooses one
condition c, then every selected witness lies in a member of c. -/
theorem tower_bounded_hits (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (order : ∀ p q, Entry_d M p q U ↔ M.mem p P ∧ M.mem q P ∧ Ft_le_d (M:=M) p q)
    (g : Generic_d M P U P G) : BoundedHits C w δ P U G := by
  intro F Y fn rows
  have predense (n D) (nD : Rd_entry_d (M:=M) n D F) : Ct_predense_d I w V D := by
    intro p hp
    obtain ⟨q,qd,qp⟩ := (rows n D nD).2 p ((carrier p).mpr hp)
    have ok := (carrier q).mp qp.1
    obtain ⟨_,X,_,union,_⟩ := ok.1
    exact ⟨q,qd,ok,q,ok,((order q p).mp qp.2.2).2.2,ft_le_refl_l union⟩
  obtain ⟨p,gp⟩ := g.inhabited
  obtain ⟨c,_,_,_,gc,_,_,_,_,chosen,hit⟩ := ct_capture_read_l C hw wd rank carrier order
    g gp fn predense (fun n D b nD => (rows n D nD).1 b)
  have cv := ((carrier c).mp (g.proper _ gc).1).1.1
  obtain ⟨β,W,hβ,rW,sub⟩ := (ZF.v_unfold_l I Z rank c).mp cv
  refine ⟨β,W,hβ,rW,fun n D nD => ?_⟩
  obtain ⟨d,b,gd,gb,_,_,bd,h⟩ := hit n D nD
  obtain ⟨_,_,_,_,stat⟩ := ((carrier d).mp (g.proper _ gd).1).1
  obtain ⟨z,hz⟩ := stat.2.2.1
  obtain ⟨q,t,qc,_,qt,tb⟩ := h z hz
  exact ⟨b,gb,bd,v_transitive_l I rW q (sub q qc) b (chosen q t n b D qt tb nD).2.1⟩

end UltimateL.Sealing
