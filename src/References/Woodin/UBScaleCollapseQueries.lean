import UBScaleFilteredDense
import UBScaleS3RootTree
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem shellSat_model {c X R : M.Domain} (source : Smem_d I c X R) (tr : M.TransitiveSet X)
    {n} (φ : Formula 1 n) (hc : φ.FreeClosed)
    (a : Fin n → (smdl_structure_l I (R:=R) source.1.2.1).Domain)
    (u : (smdl_structure_l I (R:=R) source.1.2.1).Domain) :
    shellSat X φ (fun i => (a i).val) ↔ Formula.satisfies ⟨a,fun _ => u⟩ φ := by
  exact lr_rel_decode_l I source.1 source.2 tr φ hc ⟨a,fun _ => u⟩
    ((⟨fun i => (a i).val,fun _ => X⟩ : Env M n).push X) .newest
    (fun i => .bound i.succ) rfl (fun i => rfl)

variable {ω X N B F j c R d S : M.Domain}
    (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (dst : Smem_d I d B S) (tb : M.TransitiveSet B)
    (iso : Mc_iso_d N B F)
    (back : ∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F)
    (emb : Smap_d I ω d c B X j)

include Z hw src tr dst tb iso back emb in
theorem collapse_relative {n} (φ : Formula 1 n) (hc : φ.FreeClosed)
    (a b : Fin n → M.Domain) (ax : ∀ i, M.mem (a i) X)
    (ab : ∀ i, Rd_entry_d (a i) (b i) F) :
    shellSat B φ b ↔ shellSat X φ a := by
  obtain ⟨x,hx⟩ := src.1.2.1
  obtain ⟨y,hy⟩ := dst.1.2.1
  let aa : Fin n → (smdl_structure_l I (R:=R) src.1.2.1).Domain := fun i => ⟨a i,ax i⟩
  let bb : Fin n → (smdl_structure_l I (R:=S) dst.1.2.1).Domain := fun i => ⟨b i,(iso.function.bound_l (ab i)).2⟩
  exact (shellSat_model Z dst tb φ hc bb ⟨y,hy⟩).trans
    ((smap_source_l I Z hw dst.1 src.1 emb φ hc ⟨bb,fun _ => ⟨y,hy⟩⟩
      ⟨aa,fun _ => ⟨x,hx⟩⟩ (fun i => (back _ _).mpr (ab i))).trans
      (shellSat_model Z src tr φ hc aa ⟨x,hx⟩).symm)

theorem shellSat_absolute_delta {X c R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    {n} (φ : Formula 1 n) (hc : φ.FreeClosed) (hd : φ.IsDelta0) (a : Fin n → M.Domain)
    (ax : ∀ i, M.mem (a i) X) :
    shellSat X φ a ↔ Formula.satisfies ⟨a,fun _ => X⟩ φ := by
  obtain ⟨x,hx⟩ := src.1.2.1
  let aa : Fin n → (smdl_structure_l I (R:=R) src.1.2.1).Domain := fun i => ⟨a i,ax i⟩
  have t := (shellSat_model Z src tr φ hc aa ⟨x,hx⟩).trans
    (smem_delta_image_l I src tr hd (⟨aa,fun _ => ⟨x,hx⟩⟩ : Env _ n))
  exact t.trans (Formula.closed_env_l φ hc rfl)

theorem s3_root_shellSat {φ : Formula 1 7} (hc : φ.FreeClosed) {X Q T ω a b τ p : M.Domain} :
    S3_check_d φ X Q T ω a b τ p ↔ shellSat X φ (fun i => [Q,T,ω,a,b,τ,p].get i) := by
  unfold S3_check_d shellSat
  unfold s3_check_m
  refine lr_rel_arguments_l φ hc
    (⟨fun i => [X,Q,T,ω,a,b,τ,p].get i,fun _ => X⟩ : Env M 8)
    ((⟨fun i => [Q,T,ω,a,b,τ,p].get i,fun _ => X⟩ : Env M 7).push X)
    (.bound 0) .newest _ (fun i=>.bound i.succ) rfl ?_
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))

theorem nr_root_shellSat {X Q T ω b τ p : M.Domain} :
    Nr_base_d X Q T ω b τ p ↔ shellSat X nr_base0_m (fun i => [Q,T,ω,b,τ,p].get i) := by
  unfold Nr_base_d shellSat
  unfold nr_base_m
  refine lr_rel_arguments_l nr_base0_m nr_base0_closed_l
    (⟨fun i => [X,Q,T,ω,b,τ,p].get i,fun _ => X⟩ : Env M 7)
    ((⟨fun i => [Q,T,ω,b,τ,p].get i,fun _ => X⟩ : Env M 6).push X)
    (.bound 0) .newest _ (fun i=>.bound i.succ) rfl ?_
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (fun i => i.elim0))))))

section ShellRead
variable {X₀ c₀ R₀ : M.Domain} (src₀ : Smem_d I c₀ X₀ R₀) (tr₀ : M.TransitiveSet X₀)
local_alias "L₀" => smdl_structure_l I (R:=R₀) src₀.1.2.1
include Z src₀ tr₀
set_option maxHeartbeats 1800000

theorem nr_digit_shellSat (Q T b τ i y p : L₀.Domain) :
    Nr_edge_d X₀ Q.val T.val b.val τ.val i.val y.val p.val ↔
      shellSat X₀ shellRow_m (fun j => [Q.val,T.val,b.val,τ.val,i.val,y.val,p.val].get j) := by
  have ext := smem_ext_l I src₀.1 src₀.2 tr₀ Z.1
  let args : Fin 7 → L₀.Domain := fun j => [Q,T,b,τ,i,y,p].get j
  have read := shellSat_model Z src₀ tr₀ shellRow_m shellRow_closed args Q
  have eq : (fun i => (args i).val) = fun j => [Q.val,T.val,b.val,τ.val,i.val,y.val,p.val].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun k=>k.elim0))))))))
  rw [eq] at read
  have native : Formula.satisfies (⟨args,fun _=>Q⟩ : Env L₀ 7) shellRow_m ↔ Nentry_d Q T Q b τ i y p :=
    nentry_sat_l ext (⟨args,fun _=>Q⟩ : Env L₀ 7)
      (.bound 0) (.bound 1) (.bound 0) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  exact (nr_edge_read_l I src₀ tr₀ ext Q T b τ i y p).trans (read.trans native).symm

theorem nr_base_name_shellSat (Q T ω b τ p : L₀.Domain)
    (h : Nr_base_d X₀ Q.val T.val ω.val b.val τ.val p.val) :
    shellSat X₀ shellName_m (fun i => [Q.val,τ.val].get i) := by
  have ext := smem_ext_l I src₀.1 src₀.2 tr₀ Z.1
  obtain ⟨t,check,named⟩ := (nr_base_read_l I src₀ tr₀ ext Q T ω b τ p).mp h
  let args : Fin 2 → L₀.Domain := fun i=>[Q,τ].get i
  have read := shellSat_model Z src₀ tr₀ shellName_m shellName_closed args Q
  have eq : (fun i => (args i).val) = fun i => [Q.val,τ.val].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (fun k=>k.elim0)))
  rw [eq] at read
  exact read.mpr
    ((name_sat_l L₀ ext (⟨args,fun _ => Q⟩ : Env L₀ 2) (.bound 0) (.bound 1)).mpr named.2.2.1)

end ShellRead

#print axioms nr_digit_shellSat
#print axioms nr_base_name_shellSat
#print axioms collapse_relative
#print axioms shellSat_absolute_delta
#print axioms s3_root_shellSat
#print axioms nr_root_shellSat
end UltimateL.HODSeat.UBScaleSource
