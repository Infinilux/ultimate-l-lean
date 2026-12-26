import ColumnMaximalDigitCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.Intro.Wadge
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K0" => ZF.modelsKP W
local_alias "J" => kp_pair_l K0
set_option maxHeartbeats 1500000

include Z W in
theorem vp_real_digit_code_image {w R L H o x n m r : N.Domain}
    (real : Baire_d J w R) (clock : Turns W w L H)
    (rr : N.mem r R) (code : VpRealDigitCode W R L H o x n m r) :
    VpRealDigitCode Z (e.map R) (e.map L) (e.map H) (e.map o) (e.map x) (e.map n) (e.map m) (e.map r) := by
  obtain ⟨p,pr,a,ar,b,br,px,pa,rp,rb,an,bm⟩ := code
  have pf := (real.2 p).mp pr
  have rf := (real.2 r).mp rr
  have entry u v F := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 u v F
  exact ⟨e.map p,e.mem.mpr pr,e.map a,e.mem.mpr ar,e.map b,e.mem.mpr br,
    re_image Z W e clock.left.1 pf px,re_image Z W e clock.right.1 pf pa,
    re_image Z W e clock.left.1 rf rp,re_image Z W e clock.right.1 rf rb,
    (entry o n a).mp an,(entry o m b).mp bm⟩

set_predicate VpRealDigitRead / vp_real_digit_read_m (B R L H o x n m) in N using J,W :=
  ⟪∃r∈B,r∈R∧VpRealDigitCode(R,L,H,o,x,n,m,r)⟫

/-- The actual digit set yields a real in any full submodel containing
the correct trace. A function graph in the outer universe is not taken
as a parameter of the submodel. -/
theorem vp_trace_recover_value {w R L H o F A : M.Domain}
    (real : Baire_d I w R) (ff : M.IsSetFunctionFromTo I F R R)
    {v d l h z a x : N.Domain} (inner : Baire_d J v d) (clock : Turns W v l h)
    (eqw : e.map v=w) (left : e.map l=L) (right : e.map h=H) (eqo : e.map z=o)
    (ow : M.mem o w) (sub : M.MemberSubset (e.map d) R)
    (trace : ∀t,M.mem t (e.map a)↔M.mem t A∧M.mem t (e.map d))
    (spec : ∀r,M.mem r R→∀u n m,M.mem u R→M.mem n w→M.mem m w→
      VpRealDigitCode Z R L H o u n m r→
      (M.mem r A↔∃b,Rd_entry_d u b F∧Rd_entry_d n m b))
    (xr : N.mem x d) :
    ∃b : N.Domain,Rd_entry_d (e.map x) (e.map b) F := by
  have zw : N.mem z v := e.mem.mp (eqo.symm ▸ eqw.symm ▸ ow)
  have read n m (nv : N.mem n v) (mv : N.mem m v) :
      VpRealDigitRead W a d l h z x n m↔
        ∃b,Rd_entry_d (e.map x) b F∧Rd_entry_d (e.map n) (e.map m) b := by
    constructor
    · rintro ⟨r,ra,rd,code⟩
      have cr := vp_real_digit_code_image Z W e inner clock rd code
      rw [left,right,eqo] at cr
      have cr' : VpRealDigitCode Z R L H o (e.map x) (e.map n) (e.map m) (e.map r) := by
        obtain ⟨p,pr,b,br,c,cr,px,pb,rp,rc,bn,cm⟩ := cr
        exact ⟨p,sub p pr,b,sub b br,c,sub c cr,px,pb,rp,rc,bn,cm⟩
      exact (spec (e.map r) (sub _ (e.mem.mpr rd)) (e.map x) (e.map n) (e.map m)
        (sub _ (e.mem.mpr xr)) (eqw ▸ e.mem.mpr nv) (eqw ▸ e.mem.mpr mv) cr').mp
          ((trace _).mp (e.mem.mpr ra)).1
    · intro yes
      obtain ⟨r,rd,code⟩ := vp_real_digit_code_exists W inner clock zw xr nv mv
      have cr := vp_real_digit_code_image Z W e inner clock rd code
      rw [left,right,eqo] at cr
      have cr' : VpRealDigitCode Z R L H o (e.map x) (e.map n) (e.map m) (e.map r) := by
        obtain ⟨p,pr,b,br,c,cr,px,pb,rp,rc,bn,cm⟩ := cr
        exact ⟨p,sub p pr,b,sub b br,c,sub c cr,px,pb,rp,rc,bn,cm⟩
      have ra := (spec (e.map r) (sub _ (e.mem.mpr rd)) (e.map x) (e.map n) (e.map m)
        (sub _ (e.mem.mpr xr)) (eqw ▸ e.mem.mpr nv) (eqw ▸ e.mem.mpr mv) cr').mpr yes
      exact ⟨r,e.mem.mp ((trace _).mpr ⟨ra,e.mem.mpr rd⟩),rd,code⟩
  obtain ⟨b,br,xb⟩ := ff.2.2 (e.map x) (sub _ (e.mem.mpr xr))
  have bf := (real.2 b).mp br
  obtainₛ h,_rel,hr := ⟪n,m∈v | VpRealDigitRead(a,d,l,h,z,x,n,m)⟫ using J
  have hf : N.IsSetFunctionFromTo J h v v := by
    refine ⟨⟨_rel.1,?_⟩,?_,?_⟩
    · intro n m t nm nt
      obtain ⟨nv,mv,nm'⟩ := (hr n m).mp nm
      obtain ⟨_,tv,nt'⟩ := (hr n t).mp nt
      obtain ⟨b',xb',nm₀⟩ := (read n m nv mv).mp nm'
      obtain ⟨b'',xb'',nt₀⟩ := (read n t nv tv).mp nt'
      have eq := ff.1.2 _ _ _ xb'' xb'
      subst b''
      exact e.inj (((real.2 b').mp (ff.output_mem_of_pairMember xb')).1.2 _ _ _ nm₀ nt₀)
    · intro n
      constructor
      · intro nv
        obtain ⟨m,mw,nm⟩ := bf.2.2 (e.map n) (eqw ▸ e.mem.mpr nv)
        obtain ⟨m',mv,eq⟩ := (e.full v m).mp (eqw.symm ▸ mw)
        exact ⟨m',(hr n m').mpr ⟨nv,mv,(read n m' nv mv).mpr ⟨b,xb,eq.symm ▸ nm⟩⟩⟩
      · rintro ⟨m,nm⟩
        exact ((hr n m).mp nm).1
    · intro n nv
      obtain ⟨m,mw,nm⟩ := bf.2.2 (e.map n) (eqw ▸ e.mem.mpr nv)
      obtain ⟨m',mv,eq⟩ := (e.full v m).mp (eqw.symm ▸ mw)
      exact ⟨m',mv,(hr n m').mpr ⟨nv,mv,(read n m' nv mv).mpr ⟨b,xb,eq.symm ▸ nm⟩⟩⟩
  refine ⟨h,?_⟩
  have hfn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full hf
  rw [eqw] at hfn
  have heq : e.map h=b := by
    apply (fn0_of_function_l K hfn).ext_l Z.1 (fn0_of_function_l K bf)
    intro n nw
    obtain ⟨n',nv,rfl⟩ := (e.full v n).mp (eqw.symm ▸ nw)
    obtain ⟨m,mv,nm⟩ := hf.2.2 n' nv
    have yes := ((hr n' m).mp nm).2.2
    obtain ⟨b',xb',entry⟩ := (read n' m nv mv).mp yes
    have eq := ff.1.2 _ _ _ xb' xb
    exact ⟨e.map m,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 n' m h).mp nm,eq ▸ entry⟩
  exact heq.symm ▸ xb

#print axioms vp_real_digit_code_image
#print axioms vp_trace_recover_value
end UltimateL.RouteCol
