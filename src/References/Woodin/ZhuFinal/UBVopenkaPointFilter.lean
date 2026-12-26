import UBVopenkaCarrier
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

set_predicate VpPoint / vpPoint_m (S A C x q) in M using Z :=
  ⟪q ∈ C ∧ ∃ B,VpCode(S,A,q,B) ∧ x ∈ B⟫

theorem vp_empty_code (S A : M.Domain) : ∃ z E,(∀ x,¬ M.mem x E) ∧ VpCode Z S A z E := by
  obtain ⟨E,empty⟩ := KP.exists_empty K
  have od := ob_ordinal_l Z S (Structure.IsOrdinal.of_no_members empty)
  obtain ⟨z,code⟩ := vp_code_exists Z (A:=A) (fun x xe => (empty x xe).elim) od
  exact ⟨z,E,empty,code⟩

theorem vp_order_valid {S A C L z E : M.Domain} (carrier : VpCarrier Z S A C)
    (law : VpOrder Z S A C L) (bottom : VpCode Z S A z E) (empty : ∀ x,¬ M.mem x E) :
    Cond_order_d M C L z := by
  refine ⟨?_,?_,?_⟩
  · intro q qc
    obtain ⟨B,b⟩ := (carrier q).mp qc
    exact (law.1 q q).mpr ⟨qc,qc,B,B,b,b,fun _ h => h⟩
  · intro p q r pc qc rc pq qr
    obtain ⟨B,b⟩ := (carrier p).mp pc
    obtain ⟨D,d⟩ := (carrier q).mp qc
    obtain ⟨E',e⟩ := (carrier r).mp rc
    have bd := (vp_le_read Z b d).mp ((law.1 p q).mp pq).2.2
    have de := (vp_le_read Z d e).mp ((law.1 q r).mp qr).2.2
    exact (law.1 p r).mpr ⟨pc,rc,B,E',b,e,fun x xb => de x (bd x xb)⟩
  · intro q qc qz
    obtain ⟨B,b⟩ := (carrier q).mp qc
    have be := (vp_le_read Z b bottom).mp ((law.1 q z).mp qz).2.2
    have eq : B=E := Z.1.eq_of_same_members _ _ fun x => ⟨be x,fun h => (empty x h).elim⟩
    subst B
    exact vp_code_index_unique Z b bottom

theorem vp_point_nonbottom {S A C x q z E : M.Domain} (bottom : VpCode Z S A z E)
    (empty : ∀ y,¬ M.mem y E) (point : VpPoint Z S A C x q) : q≠z := by
  rintro rfl
  obtain ⟨_,B,b,xb⟩ := point
  exact empty x (vp_code_value_unique Z b bottom ▸ xb)

theorem vp_point_inhabited {S A C x : M.Domain} (ad : Ob_d S A) (xa : M.mem x A)
    (carrier : VpCarrier Z S A C) : ∃ q,VpPoint Z S A C x q := by
  obtain ⟨q,b⟩ := vp_code_exists Z (A:=A) (fun _ h => h) ad
  exact ⟨q,(carrier q).mpr ⟨A,b⟩,A,b,xa⟩

theorem vp_point_upward {S A C L x q r : M.Domain} (carrier : VpCarrier Z S A C)
    (law : VpOrder Z S A C L) (point : VpPoint Z S A C x q) (edge : Rd_entry_d q r L) :
    VpPoint Z S A C x r := by
  obtain ⟨qc,B,b,xb⟩ := point
  have rc := ((law.1 q r).mp edge).2.1
  obtain ⟨E,e⟩ := (carrier r).mp rc
  exact ⟨rc,E,e,(vp_le_read Z b e).mp ((law.1 q r).mp edge).2.2 x xb⟩

theorem vp_point_directed {S A C L x q r : M.Domain} (carrier : VpCarrier Z S A C)
    (law : VpOrder Z S A C L) (p : VpPoint Z S A C x q) (p' : VpPoint Z S A C x r) :
    ∃ s,VpPoint Z S A C x s ∧ Rd_entry_d s q L ∧ Rd_entry_d s r L := by
  obtain ⟨qc,B,b,xb⟩ := p
  obtain ⟨rc,E,e,xe⟩ := p'
  obtainₛ P,p := ⟪y ∈ B | y ∈ E⟫
  have po : Ob_d S P := by
    let φ : UnarySchema 2 := ⟨closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (.conj (.mem .newest (.bound 2)) (.mem .newest (.bound 3))))⟩
    let ρ : Env M 2 := ⟨fun i => [B,E].get i,fun _ => S⟩
    apply ob_closed_l Z S φ ρ (Fin.cases (vp_code_od Z b) (Fin.cases (vp_code_od Z e) (fun i => i.elim0)))
    intro Y
    have read : φ.denote ρ Y ↔ ∀ y,M.mem y Y ↔ M.mem y B ∧ M.mem y E := by
      simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
        Formula.satisfies_conj_iff,Formula.satisfies_mem_iff]
      rfl
    exact read.trans ⟨fun y => Z.1.eq_of_same_members Y P fun t => (y t).trans (p t).symm,
      fun eq => eq.symm ▸ p⟩
  obtain ⟨s,code⟩ := vp_code_exists Z (A:=A) (fun y yp => b.1 y ((p y).mp yp).1) po
  have sc := (carrier s).mpr ⟨P,code⟩
  exact ⟨s,⟨sc,P,code,(p x).mpr ⟨xb,xe⟩⟩,
    (law.1 s q).mpr ⟨sc,qc,P,B,code,b,fun y yp => ((p y).mp yp).1⟩,
    (law.1 s r).mpr ⟨sc,rc,P,E,code,e,fun y yp => ((p y).mp yp).2⟩⟩

set_predicate VpBad / vpBad_m (S A C D B x) in M using Z :=
  ⟪x ∈ B ∧ ¬ ∃ q ∈ D,q ∈ C ∧ ∃ E,VpCode(S,A,q,E) ∧ x ∈ E⟫

/-- The genuine dense-meeting argument: complement of the union of a
definable dense family is itself OD[S], not just an arbitrary set. -/
theorem vp_point_meets_od {S A C L z O x p D : M.Domain}
    (ad : Ob_d S A) (carrier : VpCarrier Z S A C) (law : VpOrder Z S A C L)
    (bottom : VpCode Z S A z O) (empty : ∀ y,¬ M.mem y O)
    (point : VpPoint Z S A C x p) (dd : Ob_d S D)
    (dense : Dense_d M C L z (fun q => M.mem q D) p) :
    ∃ q,VpPoint Z S A C x q ∧ M.mem q D := by
  apply Classical.byContradiction
  intro no
  obtain ⟨pc,B,b,xb⟩ := point
  obtainₛ H,h := ⟪y ∈ B | VpBad(S,A,C,D,B,y)⟫
  have spec y : M.mem y H ↔ VpBad Z S A C D B y :=
    (h y).trans ⟨And.right,fun yes => ⟨yes.1,yes⟩⟩
  have ho : Ob_d S H := by
    let φ : UnarySchema 5 := ⟨closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (vpBad_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest))⟩
    let ρ : Env M 5 := ⟨fun i => [S,A,C,D,B].get i,fun _ => S⟩
    have co := oa_bracket_l.mp (ha_oa_l (vp_carrier_hod Z ad carrier))
    apply ob_closed_l Z S φ ρ (Fin.cases (ob_parameter_l Z S)
      (Fin.cases ad (Fin.cases co (Fin.cases dd (Fin.cases (vp_code_od Z b) (fun i => i.elim0))))))
    intro Y
    have read : φ.denote ρ Y ↔ ∀ y,M.mem y Y ↔ VpBad Z S A C D B y := by
      simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
        Formula.satisfies_mem_iff,vpBad_sat_l Z]
      rfl
    exact read.trans ⟨fun y => Z.1.eq_of_same_members Y H fun t => (y t).trans (spec t).symm,
      fun eq => eq.symm ▸ spec⟩
  have xh : M.mem x H := (spec x).mpr ⟨xb,fun ⟨q,qd,qc,E,code,xe⟩ => no ⟨q,⟨qc,E,code,xe⟩,qd⟩⟩
  obtain ⟨q,qcode⟩ := vp_code_exists Z (A:=A) (fun y yh => b.1 y ((spec y).mp yh).1) ho
  have qc := (carrier q).mpr ⟨H,qcode⟩
  have qp : Rd_entry_d q p L := (law.1 q p).mpr ⟨qc,pc,H,B,qcode,b,
    fun y yh => ((spec y).mp yh).1⟩
  have qnz := vp_point_nonbottom Z bottom empty ⟨qc,H,qcode,xh⟩
  obtain ⟨r,⟨rc,rnz,rq⟩,rd⟩ := dense q ⟨qc,qnz,qp⟩
  obtain ⟨E,e⟩ := (carrier r).mp rc
  have ne : ∃ y,M.mem y E := by
    apply Classical.byContradiction
    intro n
    have eq : E=O := Z.1.eq_of_same_members _ _ fun y =>
      ⟨fun h => (n ⟨y,h⟩).elim,fun h => (empty y h).elim⟩
    subst E
    exact rnz (vp_code_index_unique Z e bottom)
  obtain ⟨y,ye⟩ := ne
  have yh := (vp_le_read Z e qcode).mp ((law.1 r q).mp rq).2.2 y ye
  exact ((spec y).mp yh).2 ⟨r,rd,rc,E,e,ye⟩

#print axioms vp_point_directed
#print axioms vp_point_meets_od
end UltimateL.HODSeat.RelativeDegree.Vopenka
