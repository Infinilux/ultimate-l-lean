import ColumnGroundDirectFormula
import ColumnDirectFactorExtensional
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem vp_direct_bounded_witness {R a B V F X o p : M.Domain} {n : Nat}
    {φ : Formula 1 (n+1)} (cl : φ.FreeClosed) {fs : Fin n→M.Domain} (k : Fin n)
    (ff:M.IsSetFunctionFromTo J F R B) (secs : RelSectionSet R F V X)
    (cover : ∀x Y,Rd_entry_d x Y F→M.MemberSubset Y V)
    (localOD : ∀x Y y,Rd_entry_d x Y F→M.mem y Y→∃p,KPair_d M p a x∧Ob_d p y)
    (trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y)
    (ffam : ∀ x Y,Rd_entry_d x Y F → M.mem o Y)
    (old : ∀ i,M.mem (fs i) X)
    (psub : M.MemberSubset p R)
    (yes : ∀ x,M.mem x p → GroundTruthAt (Formula.existsMem (.bound k) φ) fs x) :
    ∃ h,M.mem h X ∧ ∀ x,M.mem x p →
      GroundTruthAt (.conj (.mem .newest (.bound k.succ)) φ) (fin_cases h fs) x := by
  obtainₛ D,dr := ⟪R ∪ V⟫
  let ψ : BinarySchema n := ⟨Definitional.ClosedFormula.of_open (factorDirectFormula φ) (factorDirectFormula_closed cl)⟩
  let ρ : Env M n := ⟨fs,fun _=>o⟩
  obtain ⟨P₀,_,pr₀⟩ := ZF.exists_setRelationOn_of_denote Z J ψ ρ D
  have pr x y : Rd_entry_d x y P₀ ↔ M.mem x D ∧ M.mem y D ∧ GroundDirectAt φ fs x y := by
    change M.PairMember J x y P₀ ↔ _
    rw [pr₀ x y]
    refine and_congr_right (fun _=>and_congr_right (fun _=>?_))
    rw [BinarySchema.denote_iff]
    simp only [ψ,Definitional.ClosedFormula.erase_of_open]
    exact factorDirectFormula_read Z cl fs x y
  let f := fs k
  obtainₛ P,_rel,pp := ⟪x,y ∈ D | (x ∈ p ∧ rd_entry0_sat_l(x,y,P₀) ∧ ∃ z,rd_entry0_sat_l(x,z,f) ∧ y ∈ z)
    ∨ (x ∉ p ∧ y=o)⟫ using J
  obtain ⟨h,hX,hr⟩ := vp_factor_section_choice Z ff secs cover localOD (P:=P) (by
    intro x Y xY
    have xr:=ff.input_mem_of_pairMember xY
    have oY:=ffam x Y xY
    have md y (yy : M.mem y Y) := cover x Y xY y yy
    by_cases xp : M.mem x p
    · obtain ⟨u,uu,h⟩ := yes x xp
      obtain ⟨y,yu,yt⟩ := (Formula.satisfies_existsMem_iff _ _ _).mp h
      have ukY := ((secs (fs k)).mp (old k)).2 x Y (u k) xY (uu k)
      have yY := trans x Y xY (u k) ukY y yu
      have xd := (dr x).mpr (.inl xr)
      have yd := (dr y).mpr (.inr (md y yY))
      exact ⟨y,yY,(pp x y).mpr ⟨xd,yd,.inl ⟨xp,(pr x y).mpr ⟨xd,yd,u,uu,yt⟩,u k,uu k,yu⟩⟩⟩
    · exact ⟨o,oY,(pp x o).mpr ⟨(dr x).mpr (.inl xr),(dr o).mpr (.inr (md o oY)),.inr ⟨xp,rfl⟩⟩⟩)
  refine ⟨h,hX,?_⟩
  intro x xp
  obtain ⟨y,yV,xy⟩ := (fn0_function_l K ((secs h).mp hX).1).2.2 x (psub x xp)
  rcases ((pp x y).mp (hr x y xy)).2.2 with ⟨_,pt,z,xz,yz⟩|⟨no,_⟩
  · obtain ⟨u,uu,hh⟩ := ((pr x y).mp pt).2.2
    have eq := (fn0_function_l K ((secs (fs k)).mp (old k)).1).1.2 x z (u k) xz (uu k)
    refine ⟨fin_cases y u,(fun i=>Fin.cases xy uu i), (Formula.satisfies_conj_iff _ _ _).mpr ⟨?_,?_⟩⟩
    · apply (Formula.satisfies_mem_iff _ _ _).mpr
      change M.mem y (u k)
      exact eq ▸ yz
    · exact hh
  · exact (no xp).elim

#print axioms vp_direct_bounded_witness
end UltimateL.RouteCol

