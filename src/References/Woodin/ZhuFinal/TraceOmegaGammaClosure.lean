import TraceCountableJoin
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.Sealing.Reduction UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}}

/- The *external set-function graph itself* descends, not just its rows.
This holds for a sequence belonging to outer V, not an arbitrary external
Nat-indexed family if V is ill-founded. -/
set_option maxHeartbeats 2000000 in
theorem trace_closed_omega_real_sets (C : M.Models ZFC) {w R Γ S H Y : M.Domain}
    (real : Baire_d (pairs C) w R)
    (top : TopGamma (M:=M) w R Γ) (trace : Trace (M:=M) R Γ) (s : Seed (M:=M) Γ R S)
    (family : Fn0_d w Y H) (br : ∀ i B, Rd_entry_d i B H → M.MemberSubset B R)
    (inD : ∀ i B, Rd_entry_d i B H → La_d S B) : La_d S H := by
  let Z := ZFC.models_zf_l C
  let k := ZF.modelsKP Z
  let L := relativeModel Z S
  let W := la_model_zf_l S Z s.transitive
  let u := la_inner_l Z s.transitive
  let e : FullMap L M := ⟨Subtype.val,u.inj,u.full⟩
  let r := s.real Z
  obtain ⟨v,hv⟩ := reflect_reals Z W u (r:=r) real
  obtain rfl : w=e.map v := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W k hv.1)
  obtain ⟨a,empty,aw⟩ := hv.1.1.1
  have emp y (ya : M.mem y a.val) : False := by
    obtain ⟨t,ta,_⟩ := (e.full a y).mp ya
    exact empty t ta
  obtain ⟨E,_,en,rows⟩ := trace_countable_tagged_join C real emp aw top trace s family br inD
  let c : L.Domain := ⟨E,en⟩
  obtain ⟨P,power⟩ := ZF.exists_powerSet W r
  obtainₛ F,ff,rd := ⟪j ∈ v ↦ b ∈ P | ReadTag(v,r,a,j,c,b)⟫ using (kp_pair_l (ZF.modelsKP W))
  case total =>
    intro j _
    obtainₛ b,rb := ⟪x ∈ r | ∃ y ∈ r, Shift(v,y,x) ∧ rd_entry0_sat_l(a,j,y) ∧ y ∈ c⟫
    exact ⟨b,rb⟩
  case unique =>
    intro j _ p q pr qr
    exact W.1.eq_of_same_members p q fun x=>(pr x).trans (qr x).symm
  case bound =>
    intro j b _ pr
    exact (power b).mpr fun x xb=>((pr x).mp xb).1
  have up := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair k) e.map e.inj e.full ff
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have rowEq j b (jb : Rd_entry_d (M:=L) j b F) (B) (ib : Rd_entry_d (M:=M) j.val B H) :
      b.val=B := by
    obtain ⟨_,seen⟩ := (rd j b).mp jb
    have row := (rows j.val B ib).1
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xb
      obtain ⟨h,hb,rfl⟩ := (e.full b x).mp xb
      obtain ⟨hr,y,yr,sh,hj,ys⟩ := (seen h).mp hb
      exact (row y.val yr h.val hr ((shift_image Z W u).mp sh) ((edge a j y).mp hj)).mp ys
    · intro xb
      obtain ⟨h,hr,rfl⟩ := (e.full r x).mp (br j.val B ib x xb)
      obtain ⟨y,yr,aj,sh⟩ := prepend_real W hv empty ((rd j b).mp jb).1 hr
      have yc := (row y.val yr h.val hr ((shift_image Z W u).mp sh) ((edge a j y).mp aj)).mpr xb
      exact e.mem.mpr ((seen h).mpr ⟨hr,y,yr,sh,aj,yc⟩)
  have eq : F.val=H := by
    apply up.1.1.eq_of_pairMember_iff Z.1 (fn0_function_l k family).1.1
    intro i B
    constructor
    · intro ib
      obtain ⟨j,jv,rfl⟩ := (e.full v i).mp (up.input_mem_of_pairMember ib)
      obtain ⟨b,_,rfl⟩ := (e.full P B).mp (up.output_mem_of_pairMember ib)
      obtain ⟨A,_,ia⟩ := family.2.1 j.val jv
      change Rd_entry_d (M:=M) j.val b.val H
      rw [rowEq j b ((edge j b F).mpr ib) A ia]
      exact ia
    · intro ib
      obtain ⟨j,jv,rfl⟩ := (e.full v i).mp (family.bound_l ib).1
      obtain ⟨b,_,jb⟩ := ff.2.2 j jv
      exact rowEq j b jb B ib ▸ (edge j b F).mp jb
  exact eq ▸ F.property

#print axioms trace_closed_omega_real_sets
end UltimateL.RouteOrdGame
