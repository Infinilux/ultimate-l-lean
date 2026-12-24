import UltimateL_WoodinSteelNamedSharpMeasure
import UltimateL_WoodinSteelNamedSharpReduction
/-! Presentation of a marked finite tuple by genuine real entries, with an HF
mask for the two non-real names. Reading a normalized row is single-valued. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate NamedFlag / namedFlag_m (o l t C R flag d y) in M using Z.1 :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(flag,o) ∧ Formula.satisfies_extensionalEq_iff_eq(y,d)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(flag,l) ∧ Formula.satisfies_extensionalEq_iff_eq(y,C)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(flag,t) ∧ Formula.satisfies_extensionalEq_iff_eq(y,R))⟫

set_predicate NamedPatch / namedPatch_m (o l t C R mask dat raw) in M using I,Z.1 :=
  ⟪∀ a, a ∈ raw ↔ ∃ i d flag y, rd_entry0_sat_l(i,d,dat) ∧ rd_entry0_sat_l(i,flag,mask) ∧
    NamedFlag(o,l,t,C,R,flag,d,y) ∧ kpair0_sat_l(a,i,y)⟫

set_predicate NamedLookup / namedLookup_m (o l t C R D row) in M using I,Z.1 :=
  ⟪∃ h dat c mask raw j, kpair0_sat_l(row,h,dat) ∧ kpair0_sat_l(h,c,mask) ∧
    NamedPatch(o,l,t,C,R,mask,dat,raw) ∧ kpair0_sat_l(j,c,raw) ∧ j ∈ D⟫

include Z in
theorem named_patch_unique {o l t C R mask dat s q : M.Domain}
    (s0 : NamedPatch (M:=M) o l t C R mask dat s) (q0 : NamedPatch (M:=M) o l t C R mask dat q) : s=q :=
  Z.1.eq_of_same_members _ _ (fun a => (s0 a).trans (q0 a).symm)

theorem named_patch_seq {o l t C R mask dat raw : M.Domain} {n : Nat} {y d fl : Fin n → M.Domain}
    (ys : Wt_seq_d I y raw) (ds : Wt_seq_d I d dat) (fs : Wt_seq_d I fl mask)
    (law : ∀ j z, NamedFlag (M:=M) o l t C R (fl j) (d j) z ↔ z = y j) :
    NamedPatch (M:=M) o l t C R mask dat raw := by
  intro a
  constructor
  · intro ha
    obtain ⟨i,z,az⟩ := ys.pairs a ha
    obtain ⟨j,hn,rfl⟩ := (ys.entries i z).mp ⟨a,az,ha⟩
    exact ⟨i,d j,fl j,y j,(ds.entries i _).mpr ⟨j,hn,rfl⟩,
      (fs.entries i _).mpr ⟨j,hn,rfl⟩,(law j _).mpr rfl,az⟩
  · rintro ⟨i,_,_,z,id,iff',hz,ap⟩
    obtain ⟨j,hn,rfl⟩ := (ds.entries i _).mp id
    obtain ⟨k,hn',rfl⟩ := (fs.entries i _).mp iff'
    obtain rfl : j=k := Fin.ext (num_injective_l K hn hn')
    obtain rfl := (law j z).mp hz
    obtain ⟨a',ap',ar⟩ := (ys.entries i _).mpr ⟨j,hn,rfl⟩
    exact (kpair_unique_l M Z.1 ap' ap) ▸ ar

set_predicate NamedTableRow / namedTableRow_m (w V o l t C R D row) in M using I,Z.1 :=
  ⟪(∃ key ∈ V, ∃ q, kpair0_sat_l(row,key,q) ∧
     ∀ a ∈ q, ∃ i ∈ w, ∃ x ∈ R, kpair0_sat_l(a,i,x)) ∧ NamedLookup(o,l,t,C,R,D,row)⟫

theorem named_normalize_table {w R C o l t V : M.Domain} (hw : M.IsOmega w) (D : M.Domain) :
    ∃ D', (∀ row, M.mem row D' ↔ NamedTableRow (M:=M) w V o l t C R D row) ∧ ∀ {n q hdr mask key row raw j}, M.mem n w → M.IsSetFunctionFromTo I q n R →
      M.mem key V → KPair_d M key hdr mask → KPair_d M row key q →
      NamedPatch (M:=M) o l t C R mask q raw → KPair_d M j hdr raw → (M.mem row D' ↔ M.mem j D) := by
  obtainₛ P,pairs := ⟪w × R⟫ using I
  obtainₛ Q,pow := ⟪𝒫(P)⟫
  obtainₛ U,univ := ⟪V × Q⟫ using I
  obtainₛ D',norm := ⟪r ∈ U | NamedLookup(o,l,t,C,R,D,r)⟫
  have ext row : M.mem row U ↔ ∃ key, M.mem key V ∧ ∃ q, KPair_d M row key q ∧
      ∀ a, M.mem a q → ∃ i, M.mem i w ∧ ∃ x, M.mem x R ∧ KPair_d M a i x := by
    constructor
    · intro hu
      obtain ⟨key,kv,q,qp,rp⟩ := (univ row).mp hu
      exact ⟨key,kv,q,rp,fun a aq => (pairs a).mp ((pow q).mp qp a aq)⟩
    · rintro ⟨key,kv,q,rp,qp⟩
      exact (univ row).mpr ⟨key,kv,q,(pow q).mpr (fun a aq => (pairs a).mpr (qp a aq)),rp⟩
  refine ⟨D',fun row => (norm row).trans (and_congr_left (fun _ => ext row)),?_⟩
  intro n q hdr mask key row raw j nw fn keyV hc rq patch jr
  constructor
  · intro ha
    obtain ⟨key',q',c',mask',s,j',rq',hc',p',jr',enter⟩ := ((norm row).mp ha).2
    obtain ⟨rfl,rfl⟩ := I.injective rq rq'
    obtain ⟨rfl,rfl⟩ := I.injective hc hc'
    obtain rfl := named_patch_unique Z patch p'
    exact (kpair_unique_l M Z.1 jr' jr) ▸ enter
  · intro hj
    have cover : M.mem q Q := (pow q).mpr (fun a aq => by
      obtain ⟨i,x,ix⟩ := fn.1.1 a aq
      have ent : M.PairMember I i x q := ⟨a,ix,aq⟩
      obtain ⟨y,yr,iy⟩ := fn.2.2 i ((fn.2.1 i).mpr ⟨x,ent⟩)
      exact (pairs a).mpr ⟨i,(hw.isOrdinal K).transitive _ nw _ ((fn.2.1 i).mpr ⟨x,ent⟩),x,(fn.1.2 _ _ _ iy ent) ▸ yr,ix⟩)
    exact (norm row).mpr ⟨(univ row).mpr ⟨key,keyV,q,cover,rq⟩,key,q,hdr,mask,raw,j,rq,hc,patch,jr,hj⟩

end UltimateL.Intro.RankMarker.SteelCaseTwo
