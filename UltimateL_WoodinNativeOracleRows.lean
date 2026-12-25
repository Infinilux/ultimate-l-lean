import UltimateL_WoodinSameRealsSequences
import YesMetaZFC.SetTheory.Descriptive.Coding.RealChoice

/-! A fixed real-bounded reader using an old oracle, together with an
upper real sequence of read codes, gives one lower table. No lower
choice of the rows or transfer of the upper sequence of sets is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
universe u v

section Syntax
variable (φ : Rt_form_m 2)
private noncomputable def uniformOracleRow_m {n} (A R c x : Term n) : Formula 1 n :=
  rt_lower_m φ A R (fun i => [c,x].get i)

private theorem uniformOracleRow_m_freeClosed {n} (A R c x : Term n)
    (ac : A.freeSupport = []) (rc : R.freeSupport = [])
    (cc : c.freeSupport = []) (xc : x.freeSupport = []) :
    (uniformOracleRow_m φ A R c x).FreeClosed :=
  rt_lower_closed_l φ A R _ ac rc (Fin.cases cc (Fin.cases xc (fun j => j.elim0)))

attribute [local simp] uniformOracleRow_m_freeClosed

private theorem uniformOracleRow_sat_l {M : Structure.{u}} (ext : Extensional M)
    {n} (η : Env M n) (A R c x : Term n) :
    Formula.satisfies η (uniformOracleRow_m φ A R c x) ↔
      Rt_truth_d (A.eval η) (R.eval η) φ (fun i => [c.eval η,x.eval η].get i) := by
  have eq : (fun i : Fin 2 => ([c,x].get i).eval η) = fun i => [c.eval η,x.eval η].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))
  exact (rt_lower_sat_l ext φ η A R _).trans
    (Iff.of_eq (congrArg (Rt_truth_d (A.eval η) (R.eval η) φ) eq))
end Syntax

variable {N : Structure.{u}} {D : Structure.{v}} (W : N.Models ZF) (Z : D.Models ZF)
    (e : FullMap N D)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem gh_native_oracle_rows {w R A : N.Domain} {f : D.Domain}
    (real : Baire_d I w R) (up : Baire_d J (e.map w) (e.map R))
    (codes : Fn0_d (e.map w) (e.map R) f) (φ : Rt_form_m 2) :
    ∃ C : N.Domain, ∀ i x, Rd_entry_d i x C ↔ N.mem i w ∧ N.mem x R ∧
      ∃ c, Rd_entry_d (e.map i) c f ∧
        Rt_truth_d (e.map A) (e.map R) φ (fun j => [c,e.map x].get j) := by
  obtain ⟨g,gf,rfl⟩ := real_sequence_image_of_same_reals W Z e real up codes
  obtainₛ B,un := ⟪w ∪ R⟫
  obtainₛ C,_rel,read := ⟪i,x ∈ B | i ∈ w ∧ x ∈ R ∧
    ∃ c ∈ R, rd_entry0_sat_l(i,c,g) ∧ uniformOracleRow_sat_l[φ] (A,R,c,x)⟫ using I
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have lift c x : Rt_truth_d A R φ (fun j => [c,x].get j) ↔
      Rt_truth_d (e.map A) (e.map R) φ (fun j => [e.map c,e.map x].get j) := by
    have eq : e.map ∘ (fun j : Fin 2 => [c,x].get j) = fun j => [e.map c,e.map x].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))
    exact (rt_truth_of_full_real_set (A:=A) (R:=R) e φ (fun j => [c,x].get j)).trans
      (Iff.of_eq (congrArg (Rt_truth_d (e.map A) (e.map R) φ) eq))
  refine ⟨C,fun i x => ⟨?_,?_⟩⟩
  · intro ix
    obtain ⟨_,_,iw,xr,c,_,ic,hit⟩ := (read i x).mp ix
    exact ⟨iw,xr,e.map c,(entry _ _ g).mp ic,(lift c x).mp hit⟩
  · rintro ⟨iw,xr,c,ic,hit⟩
    obtain ⟨b,br,rfl⟩ := (e.full R c).mp (codes.bound_l ic).2
    exact (read i x).mpr ⟨(un i).mpr (.inl iw),(un x).mpr (.inr xr),iw,xr,b,br,
      (entry _ _ g).mpr ic,(lift b x).mpr hit⟩

/-- Pointwise existence of readable rows is sufficient, provided all
rows use the very same real-bounded reader and the same old oracle.
Countable choice of real codes is used only in the larger model. -/
theorem gh_native_family_of_oracle_rows
    {w R A : N.Domain} {F Y : D.Domain}
    (real : Baire_d I w R) (up : Baire_d J (e.map w) (e.map R))
    (choice : Rcc_d J (e.map w) (e.map R))
    (rows : Fn0_d (e.map w) Y F) (φ : Rt_form_m 2)
    (code : ∀ i B, Rd_entry_d i B F → ∃ c, D.mem c (e.map R) ∧
      ∀ x, D.mem x (e.map R) →
        (D.mem x B ↔ Rt_truth_d (e.map A) (e.map R) φ (fun j => [c,x].get j))) :
    ∃ C : N.Domain, ∀ i x B, N.mem i w → N.mem x R → Rd_entry_d (e.map i) B F →
      (Rd_entry_d i x C ↔ D.mem (e.map x) B) := by
  let u := e.map w
  let r := e.map R
  let a := e.map A
  obtainₛ K,un := ⟪u ∪ r⟫
  obtainₛ G,_rel,read := ⟪i,c ∈ K | ∃ B, rd_entry0_sat_l(i,B,F) ∧
    ∀ x ∈ r, x ∈ B ↔ uniformOracleRow_sat_l[φ] (a,r,c,x)⟫ using J
  have total i (iw : D.mem i u) : ∃ c, D.mem c r ∧ Rd_entry_d i c G := by
    obtain ⟨B,_,iB⟩ := rows.2.1 i iw
    obtain ⟨c,cr,law⟩ := code i B iB
    exact ⟨c,cr,(read i c).mpr ⟨(un i).mpr (.inl iw),(un c).mpr (.inr cr),B,iB,law⟩⟩
  obtain ⟨f,ff,choose⟩ := choice u G (fun _ => id) total
  obtain ⟨C,readC⟩ := gh_native_oracle_rows W Z e (A:=A) real up (fn0_of_function_l (ZF.modelsKP Z) ff) φ
  refine ⟨C,fun i x B iw xr iB => (readC i x).trans ?_⟩
  have get c (ic : Rd_entry_d (e.map i) c f) : D.mem (e.map x) B ↔
      Rt_truth_d (e.map A) (e.map R) φ (fun j => [c,e.map x].get j) := by
    obtain ⟨_,_,B',iB',law⟩ := (read (e.map i) c).mp (choose _ _ ic)
    obtain rfl := (fn0_function_l (ZF.modelsKP Z) rows).1.2 _ _ _ iB' iB
    exact law (e.map x) (e.mem.mpr xr)
  constructor
  · rintro ⟨_,_,c,ic,law⟩
    exact (get c ic).mpr law
  · intro xB
    obtain ⟨c,_,ic⟩ := ff.2.2 (e.map i) (e.mem.mpr iw)
    exact ⟨iw,xr,c,ic,(get c ic).mp xB⟩

#print axioms gh_native_family_of_oracle_rows
#print axioms gh_native_oracle_rows
end UltimateL.Intro.RankMarker
