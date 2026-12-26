import UltimateL_WoodinGHShortNativeSpace

/-! Recover exactly the native truth table and quantify over all admissible
assignment spaces when checking uniqueness. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {T : M.Domain} (tr : M.TransitiveSet T)
  (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P


set_option maxHeartbeats 2200000 in
theorem gh_short_point_read (w X e a s x : (N).Domain) :
    GhShortPoint_d I w X e a s x ↔ GhShortAt Z T w.val X.val e.val a.val s.val x.val := by
  have mf := rt_smem_l Z.1 (KP.exists_pair K) tr nt P
  have fn := rt_function_from_l tr nt Z.1 (KP.exists_pair K) P
  have fill := gh_rud_fill Z tr nt rud
  have up := gh_rud_update Z tr nt rud
  have syn := rt_sformula_l K tr nt P
  have eval := gh_rud_seval Z tr nt rud
  have en := rt_entry_l tr nt Z.1
  constructor
  · rintro ⟨E,c,R,n,f,g,m,F,k,H,Y,space,sm,xx,nw,sf,hf,hg,form,tab,ky,gy⟩
    exact ⟨E.val,E.property,(gh_short_space_read Z tr nt rud w X E).mp space,
      c.val,R.val,n.val,f.val,g.val,m.val,F.val,k.val,H.val,Y.val,
      c.property,R.property,n.property,f.property,g.property,m.property,F.property,k.property,H.property,Y.property,
      (mf c X R).mp sm,xx,nw,(fn s n X).mp sf,(fill w e n s f).mp hf,
      (up f e x g).mp hg,(syn w a m F k).mp form,(eval X R E F m H).mp tab,(en k Y H).mp ky,gy⟩
  rintro ⟨E,et,space,c,R,n,f,g,m,F,k,H,Y,ct,rt,nt',ft,gt,mt,Ft,kt,Ht,Yt,sm,xx,nw,sf,hf,hg,form,tab,ky,gy⟩
  let E' : (N).Domain := ⟨E,et⟩
  let c' : (N).Domain := ⟨c,ct⟩
  let R' : (N).Domain := ⟨R,rt⟩
  let n' : (N).Domain := ⟨n,nt'⟩
  let f' : (N).Domain := ⟨f,ft⟩
  let g' : (N).Domain := ⟨g,gt⟩
  let m' : (N).Domain := ⟨m,mt⟩
  let F' : (N).Domain := ⟨F,Ft⟩
  let k' : (N).Domain := ⟨k,kt⟩
  let H' : (N).Domain := ⟨H,Ht⟩
  let Y' : (N).Domain := ⟨Y,Yt⟩
  exact ⟨E',c',R',n',f',g',m',F',k',H',Y',(gh_short_space_read Z tr nt rud w X E').mpr space,
    (mf c' X R').mpr sm,xx,nw,(fn s n' X).mpr sf,(fill w e n' s f').mpr hf,
    (up f' e x g').mpr hg,(syn w a m' F' k').mpr form,(eval X R' E' F' m' H').mpr tab,
    (en k' Y' H').mpr ky,gy⟩

theorem gh_short_unique_read (w X e a s x : (N).Domain) :
    GhShortUnique_d I w X e a s x ↔ GhShortLocal Z T w.val X.val e.val a.val s.val x.val := by
  have eq := gh_short_point_read Z tr nt rud w X e a s
  exact and_congr (eq x)
    ⟨fun h y yt hy => congrArg Subtype.val (h ⟨y,yt⟩ ((eq ⟨y,yt⟩).mpr hy)),
     fun h y hy => Subtype.ext (h y.val y.property ((eq y).mp hy))⟩

#print axioms gh_short_point_read
#print axioms gh_short_unique_read
end UltimateL.Intro.RankMarker
