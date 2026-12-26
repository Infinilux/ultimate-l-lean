import ColumnZhuCheckedTraceGeneric
import ColumnZhuRpRelativeJoin
import ColumnZhuRpNonzero
import ColumnCollapseConstructible
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

/-- One actual nonempty native product prefix contains a specified
finite list of genuine symmetric real values. The common relative
join is itself a symmetric real, and every requested coordinate
constructs from it in the actual all-ordinal prefix. -/
theorem zhu_native_finite_birth {w η U P L z o n1:M.Domain}
    (hw:M.IsOmega w)(heights:M.IsSetFunctionFromTo I η w U)
    (prod:Fp_product_d Z w η P L)(empty:∀x,¬M.mem x o)
    (n1w:M.mem n1 w)(n1s:M.SuccessorOf n1 o)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (e:FullMap M (extension_l M Z P L P G))
    (eg:∀a,Gval_d M P L P G a (e.map a))
    {n:Nat}(v:Fin (n+1)→(extension_l M Z P L P G).Domain)
    (birth:∀i,Rp_value_d Z w η P L G (v i)):
    ∃l C R b,M.mem l w∧l≠o∧
      ∃_stage:Fp_stage_d Z w η l C R b,
      let E0:=extension_l M Z C R C (fun p=>M.mem p C∧G p)
      ∃_gen0:Generic_d M C R C (fun p=>M.mem p C∧G p),
        ∃j:FullMap M E0,∃t:FullMap E0 (extension_l M Z P L P G),
          (∀a,Gval_d M C R C (fun p=>M.mem p C∧G p) a (j.map a))∧
          (∀a,t.map (j.map a)=e.map a)∧
          (∀a,(extension_l M Z P L P G).IsOrdinal a→∃x,E0.IsOrdinal x∧t.map x=a)∧
          ∀i,∃x:E0.Domain,t.map x=v i:=by
  let E:=extension_l M Z P L P G
  let ZE:=preserves_zf_l (prod.order_l Z) Z gen
  have joint : ∀{k:Nat}(a:Fin (k+1)→E.Domain), (∀i,Rp_value_d Z w η P L G (a i))→
      ∃y,Rp_value_d Z w η P L G y∧∀i,RelLe (e.map z) (a i) y:=by
    intro k
    induction k with
    | zero=>
      intro a ab
      refine ⟨a 0,ab 0,fun i=>?_⟩
      have q:i=0:=Fin.ext (by have p:=i.isLt; simp at p;omega)
      exact q.symm ▸ rel_le_refl ZE (e.map z) (a 0)
    | succ k ih=>
      intro a ab
      obtain ⟨y,yb,yl⟩:=ih (fun i=>a i.succ) (fun i=>ab i.succ)
      obtain ⟨r,rb,ar,yr⟩:=zhu_Rp_relative_join Z hw heights prod gen e.map eg (z:=z) (ab 0) yb
      exact ⟨r,rb,Fin.cases ar (fun i=>rel_le_trans ZE (yl i) yr)⟩
  obtain ⟨y,yb,yl⟩:=joint v birth
  obtain ⟨l,C,R,b,lw,ne,stage,h,hg,τ,y0,yv,yt,fy⟩:=
    (zhu_Rp_nonzero_iff Z hw empty n1w n1s heights prod gen).mp yb
  obtain ⟨gen0,tm,ti,tf,keep,base⟩:=stage.stage.extension_l Z prod hw lw heights gen
  let E0:=extension_l M Z C R C (fun p=>M.mem p C∧G p)
  let Z0:=preserves_zf_l (stage.stage.order_l Z) Z gen0
  let t:FullMap E0 E:=⟨tm,ti,tf⟩
  obtain ⟨j,jg,_⟩:=zhu_actual_checked_map Z (stage.stage.order_l Z) gen0
  have comm a:t.map (j.map a)=e.map a:=(base a (j.map a) (jg a)).unique_l (prod.order_l Z) Z gen (eg a)
  have ye:t.map y0=y:=qval_unique_l (keep y0 τ yv) yt
  have all:∀a,E.IsOrdinal a→∃b,E0.IsOrdinal b∧t.map b=a:=by
    intro a oa
    obtain ⟨b,be⟩:=zhu_prefix_all_ordinals Z hw heights prod lw stage.stage gen tm base a oa
    have eq:t.map b=a:=be
    exact ⟨b,(KP.kp_ord_image_l (ZF.modelsKP Z0) (ZF.modelsKP ZE) t.map t.inj t.full).mpr (eq.symm ▸ oa),eq⟩
  obtain ⟨S,seed⟩:=seed_exists ZE (e.map z) y
  have cap i:∃x:E0.Domain,t.map x=v i:=
    vp_la_full_capture Z0 ZE t seed all (comm z) ye ((rel_le_seed ZE seed).mp (yl i))
  exact ⟨l,C,R,b,lw,ne,stage,gen0,j,t,jg,comm,all,cap⟩

#print axioms zhu_native_finite_birth
end UltimateL.RouteCol
