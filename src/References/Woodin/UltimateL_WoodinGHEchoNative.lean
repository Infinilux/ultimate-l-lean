import UltimateL_WoodinGHEchoProbe

/-! Read a disagreement on any transitive rudimentarily closed domain. -/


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
local_alias "P₀" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P₀

set_option maxHeartbeats 2000000 in
theorem gh_echo_probe_read (w X a f L : (N).Domain) :
    GhEchoProbe_d I w X a f L ↔ GhEchoProbe Z T w.val X.val a.val f.val L.val := by
  have sm := rt_smem_l Z.1 (KP.exists_pair K) tr nt P₀
  have tab := gh_rud_seval Z tr nt rud
  have en := rt_entry_l tr nt Z.1
  have syn := rt_sformula_l K tr nt P₀
  have space := gh_short_space_read Z tr nt rud
  constructor
  · rintro ⟨D,c,R,n,F,k,G,sd,fd,cm,pr,ev,kl⟩
    exact ⟨D.val,c.val,R.val,n.val,F.val,k.val,G.val,D.property,c.property,R.property,
      n.property,F.property,k.property,G.property,(space w X D).mp sd,fd,(sm c X R).mp cm,
      (syn w a n F k).mp pr,(tab X R D F n G).mp ev,(en k L G).mp kl⟩
  rintro ⟨D,c,R,n,F,k,G,dt,ct,rt,nt',ft,kt,gt,sd,fd,cm,pr,ev,kl⟩
  exact ⟨⟨D,dt⟩,⟨c,ct⟩,⟨R,rt⟩,⟨n,nt'⟩,⟨F,ft⟩,⟨k,kt⟩,⟨G,gt⟩,
    (space w X ⟨D,dt⟩).mpr sd,fd,(sm ⟨c,ct⟩ X ⟨R,rt⟩).mpr cm,
    (syn w a ⟨n,nt'⟩ ⟨F,ft⟩ ⟨k,kt⟩).mpr pr,
    (tab X ⟨R,rt⟩ ⟨D,dt⟩ ⟨F,ft⟩ ⟨n,nt'⟩ ⟨G,gt⟩).mpr ev,(en ⟨k,kt⟩ L ⟨G,gt⟩).mpr kl⟩

theorem gh_echo_link_read (w X Y j f g : (N).Domain) :
    GhEchoLink_d I w X Y j f g ↔ GhEchoLink_d J w.val X.val Y.val j.val f.val g.val := by
  have en := rt_entry_l tr nt Z.1
  constructor
  · intro h i iw x xx y yy ix xy
    let i' : (N).Domain := ⟨i,tr w.val w.property i iw⟩
    let x' : (N).Domain := ⟨x,tr X.val X.property x xx⟩
    let y' : (N).Domain := ⟨y,tr Y.val Y.property y yy⟩
    exact (en i' y' g).mp (h i' iw x' xx y' yy ((en i' x' f).mpr ix) ((en x' y' j).mpr xy))
  intro h i iw x xx y yy ix xy
  exact (en i y g).mpr (h i.val iw x.val xx y.val yy ((en i x f).mp ix) ((en x y j).mp xy))

set_option maxHeartbeats 1600000 in
theorem gh_echo_fault_read (w X Y j : (N).Domain) :
    GhEchoFault_d I w X Y j ↔ GhEchoFault Z T w.val X.val Y.val j.val := by
  have run := gh_echo_probe_read Z tr nt rud
  have link := gh_echo_link_read Z tr nt rud
  constructor
  · rintro ⟨a,f,g,L,P,left,right,h,no⟩
    exact ⟨a.val,f.val,g.val,L.val,P.val,a.property,f.property,g.property,L.property,P.property,
      (run w X a f L).mp left,(run w Y a g P).mp right,(link w X Y j f g).mp h,no⟩
  rintro ⟨a,f,g,L,P,at',ft,gt,lt,pt,left,right,h,no⟩
  exact ⟨⟨a,at'⟩,⟨f,ft⟩,⟨g,gt⟩,⟨L,lt⟩,⟨P,pt⟩,
    (run w X ⟨a,at'⟩ ⟨f,ft⟩ ⟨L,lt⟩).mpr left,
    (run w Y ⟨a,at'⟩ ⟨g,gt⟩ ⟨P,pt⟩).mpr right,
    (link w X Y j ⟨f,ft⟩ ⟨g,gt⟩).mpr h,no⟩

#print axioms gh_echo_probe_read
#print axioms gh_echo_link_read
#print axioms gh_echo_fault_read
end UltimateL.Intro.RankMarker
