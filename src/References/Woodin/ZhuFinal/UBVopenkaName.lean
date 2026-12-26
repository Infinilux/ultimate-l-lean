import UBVopenkaHODGeneric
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

set_predicate VpDigit / vpDigit_m (S A C w q n m) in M using Z :=
  ⟪q ∈ C ∧ n ∈ w ∧ m ∈ w ∧ ∃ B,VpCode(S,A,q,B) ∧ (∃ y,y ∈ B) ∧
    ∀ y ∈ B,rd_entry0_sat_l(n,m,y)⟫
set_predicate VpName / vpName_m (S A C w N) in M using Z.1,Z :=
  ⟪(∀ q k,rd_entry0_sat_l(q,k,N) ↔ ∃ n m,kpair0_sat_l(k,n,m) ∧ VpDigit(S,A,C,w,q,n,m)) ∧
    ∀ p ∈ N,∃ q k,kpair0_sat_l(p,q,k)⟫

theorem vp_name_exists (S A C w : M.Domain) : ∃ N,VpName Z S A C w N := by
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K w w
  obtainₛ W,un := ⟪C ∪ P⟫
  obtainₛ N,rel,law := ⟪q,k ∈ W | ∃ n m,kpair0_sat_l(k,n,m) ∧ VpDigit(S,A,C,w,q,n,m)⟫ using J
  refine ⟨N,fun q k => (law q k).trans ⟨fun h => h.2.2,?_⟩,rel.1⟩
  rintro ⟨n,m,pair,yes⟩
  exact ⟨(un q).mpr (.inl yes.1),(un k).mpr (.inr ((prod k).mpr ⟨n,yes.2.1,m,yes.2.2.1,pair⟩)),n,m,pair,yes⟩

theorem vp_name_hod {S A C w N : M.Domain} (ad : Ob_d S A) (hw : M.IsOmega w)
    (carrier : VpCarrier Z S A C) (name : VpName Z S A C w N) : Hb_d S N := by
  have od : Ob_d S N := by
    let φ : UnarySchema 4 := ⟨closedₛ vpName_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
    let ρ : Env M 4 := ⟨fun i => [S,A,C,w].get i,fun _ => S⟩
    have co := oa_bracket_l.mp (ha_oa_l (vp_carrier_hod Z ad carrier))
    have wo := ob_ordinal_l Z S (hw.isOrdinal K)
    apply ob_closed_l Z S φ ρ (Fin.cases (ob_parameter_l Z S)
      (Fin.cases ad (Fin.cases co (Fin.cases wo (fun i => i.elim0)))))
    intro X
    have read : φ.denote ρ X ↔ VpName Z S A C w X := by
      simp only [φ,schema_eval,vpName_sat_l Z]
      rfl
    constructor
    · intro x
      have xs := read.mp x
      apply Z.1.eq_of_same_members
      intro p
      constructor
      · intro px
        obtain ⟨q,k,pair⟩ := xs.2 p px
        obtain ⟨u,up,un⟩ := (name.1 q k).mpr ((xs.1 q k).mp ⟨p,pair,px⟩)
        exact kpair_unique_l M Z.1 pair up ▸ un
      · intro pn
        obtain ⟨q,k,pair⟩ := name.2 p pn
        obtain ⟨u,up,ux⟩ := (xs.1 q k).mpr ((name.1 q k).mp ⟨p,pair,pn⟩)
        exact kpair_unique_l M Z.1 pair up ▸ ux
    · rintro rfl
      exact read.mpr name
  apply ha_of_members_l Z (oa_bracket_l.mpr od)
  intro p pn
  obtain ⟨q,k,pair⟩ := name.2 p pn
  obtain ⟨n,m,nm,yes⟩ := (name.1 q k).mp ⟨p,pair,pn⟩
  have oq := ((carrier q).mp yes.1).elim fun B code => vp_code_ordinal Z code
  have hn := (hw.isOrdinal K).mem yes.2.1
  have hm := (hw.isOrdinal K).mem yes.2.2.1
  exact ha_kpair_l Z (ha_ordinal_l Z false S oq)
    (ha_kpair_l Z (ha_ordinal_l Z false S hn) (ha_ordinal_l Z false S hm) nm) pair

include Z in
theorem vp_cylinder_od {S B n m : M.Domain} (bo : Ob_d S B) (on : M.IsOrdinal n) (om : M.IsOrdinal m) :
    ∃ E,Ob_d S E ∧ ∀ y,M.mem y E ↔ M.mem y B ∧ Rd_entry_d n m y := by
  obtainₛ E,e := ⟪y ∈ B | rd_entry0_sat_l(n,m,y)⟫
  refine ⟨E,?_,e⟩
  let φ : UnarySchema 3 := ⟨closedₛ .forallE (.iff (.mem .newest (.bound 1))
    (.conj (.mem .newest (.bound 2)) (rd_entry0_m (.bound 3) (.bound 4) .newest)))⟩
  let ρ : Env M 3 := ⟨fun i => [B,n,m].get i,fun _ => S⟩
  apply ob_closed_l Z S φ ρ (Fin.cases bo (Fin.cases (ob_ordinal_l Z S on)
    (Fin.cases (ob_ordinal_l Z S om) (fun i => i.elim0))))
  intro T
  have read : φ.denote ρ T ↔ ∀ y,M.mem y T ↔ M.mem y B ∧ Rd_entry_d n m y := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  exact read.trans ⟨fun h => Z.1.eq_of_same_members T E fun y => (h y).trans (e y).symm,
    fun eq => eq.symm ▸ e⟩

/-- Exact digit realisation by point generics. No loss from the
canonical least ordinal presentation of conditions. -/
theorem vp_point_realizes {w R S A C N x : M.Domain}
    (real : Baire_d J w R) (ad : Ob_d S A) (sub : M.MemberSubset A R)
    (xa : M.mem x A) (carrier : VpCarrier Z S A C)
    (name : VpName Z S A C w N) :
    ∀ n m,Rd_entry_d n m x ↔ ∃ q k,VpPoint Z S A C x q ∧
      KPair_d M k n m ∧ Rd_entry_d q k N := by
  have xf := (real.2 x).mp (sub x xa)
  intro n m
  constructor
  · intro nm
    have nw := xf.input_mem_of_pairMember nm
    have mw := xf.output_mem_of_pairMember nm
    obtain ⟨E,eo,e⟩ := vp_cylinder_od Z ad ((real.1.isOrdinal K).mem nw) ((real.1.isOrdinal K).mem mw)
    have xe := (e x).mpr ⟨xa,nm⟩
    obtain ⟨q,code⟩ := vp_code_exists Z (A:=A) (fun y ye => ((e y).mp ye).1) eo
    have qc := (carrier q).mpr ⟨E,code⟩
    obtain ⟨k,pair⟩ := J.total n m
    exact ⟨q,k,⟨qc,E,code,xe⟩,pair,(name.1 q k).mpr ⟨n,m,pair,qc,nw,mw,E,code,⟨x,xe⟩,
      fun y ye => ((e y).mp ye).2⟩⟩
  · rintro ⟨q,k,⟨_,B,b,xb⟩,pair,qk⟩
    obtain ⟨n',m',pair',_,_,_,E,e,_,digits⟩ := (name.1 q k).mp qk
    obtain ⟨en,em⟩ := J.injective pair' pair
    subst n'
    subst m'
    exact digits x (vp_code_value_unique Z b e ▸ xb)

theorem vp_digits_dense_od {w R S A C L z O n : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R)
    (ad : Ob_d S A) (carrier : VpCarrier Z S A C) (law : VpOrder Z S A C L)
    (bottom : VpCode Z S A z O) (empty : ∀ y,¬ M.mem y O)
    (nw : M.mem n w) :
    ∃ D,Ob_d S D ∧ (∀ q,M.mem q D ↔ ∃ m,VpDigit Z S A C w q n m) ∧
      ∀ p,M.mem p C → Dense_d M C L z (fun q => M.mem q D) p := by
  obtainₛ D,d := ⟪q ∈ C | ∃ m,VpDigit(S,A,C,w,q,n,m)⟫
  have read q : M.mem q D ↔ ∃ m,VpDigit Z S A C w q n m :=
    (d q).trans ⟨And.right,fun ⟨m,h⟩ => ⟨h.1,m,h⟩⟩
  have od : Ob_d S D := by
    let φ : UnarySchema 5 := ⟨closedₛ .forallE (.iff (.mem .newest (.bound 1)) (.existsE
      (vpDigit_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) (.bound 7) .newest)))⟩
    let ρ : Env M 5 := ⟨fun i => [S,A,C,w,n].get i,fun _ => S⟩
    have co := oa_bracket_l.mp (ha_oa_l (vp_carrier_hod Z ad carrier))
    have wo := ob_ordinal_l Z S (real.1.isOrdinal K)
    have no := ob_ordinal_l Z S ((real.1.isOrdinal K).mem nw)
    apply ob_closed_l Z S φ ρ (Fin.cases (ob_parameter_l Z S) (Fin.cases ad (Fin.cases co
      (Fin.cases wo (Fin.cases no (fun i => i.elim0))))))
    intro E
    have test : φ.denote ρ E ↔ ∀ q,M.mem q E ↔ ∃ m,VpDigit Z S A C w q n m := by
      simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,
        Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,vpDigit_sat_l Z Z.1]
      rfl
    exact test.trans ⟨fun h => Z.1.eq_of_same_members E D fun q => (h q).trans (read q).symm,
      fun eq => eq.symm ▸ read⟩
  refine ⟨D,od,read,fun p pc q hq => ?_⟩
  obtain ⟨qc,qnz,qp⟩ := hq
  obtain ⟨B,b⟩ := (carrier q).mp qc
  have ne : ∃ y,M.mem y B := by
    apply Classical.byContradiction
    intro no
    have eq : B=O := Z.1.eq_of_same_members _ _ fun y => ⟨fun h => (no ⟨y,h⟩).elim,fun h => (empty y h).elim⟩
    subst B
    exact qnz (vp_code_index_unique Z b bottom)
  obtain ⟨y,yb⟩ := ne
  have yr := sub y (b.1 y yb)
  obtain ⟨m,mw,nm⟩ := ((real.2 y).mp yr).2.2 n nw
  obtain ⟨E,eo,e⟩ := vp_cylinder_od Z (vp_code_od Z b)
    ((real.1.isOrdinal K).mem nw) ((real.1.isOrdinal K).mem mw)
  have ye := (e y).mpr ⟨yb,nm⟩
  obtain ⟨r,code⟩ := vp_code_exists Z (A:=A) (fun t te => b.1 t ((e t).mp te).1) eo
  have rc := (carrier r).mpr ⟨E,code⟩
  have rnz := vp_point_nonbottom Z bottom empty ⟨rc,E,code,ye⟩
  exact ⟨r,⟨rc,rnz,(law.1 r q).mpr ⟨rc,qc,E,B,code,b,fun t te => ((e t).mp te).1⟩⟩,
    (read r).mpr ⟨m,rc,nw,mw,E,code,⟨y,ye⟩,fun t te => ((e t).mp te).2⟩⟩

#print axioms vp_name_hod
#print axioms vp_point_realizes
#print axioms vp_digits_dense_od
end UltimateL.HODSeat.RelativeDegree.Vopenka
