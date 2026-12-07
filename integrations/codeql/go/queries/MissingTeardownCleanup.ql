/**
 * @name Missing bulk teardown cleanup for Go resource map/slice
 * @description Detects Go structs storing resources in maps/slices without any bulk
 *              `clear()`/`Close()` teardown method.
 * @kind problem
 * @problem.severity warning
 * @precision medium
 * @id ilvm/go/missing-teardown-cleanup
 * @tags reliability
 *       state-machine
 *       resource-leak
 */

import go
import lib.IlvmStateLifecycle

from StructType st, TypeSpec ts, Field f
where
  ts.getType().getUnderlyingType() = st and
  (f.getType().getUnderlyingType() instanceof MapType or f.getType().getUnderlyingType() instanceof SliceType) and
  exists(MethodDecl pm, ControlFlow::Node w | populatesRecvField(st, pm, w, f)) and
  exists(MethodDecl rm, ControlFlow::Node c | clearsRecvField(st, rm, c, f)) and
  not exists(MethodDecl tm, ControlFlow::Node b | bulkClearsRecvField(st, tm, b, f))
select ts,
  "Go struct `" + ts.getName() + "` populates and deletes from `" + f.getName() +
    "` without any bulk `clear()`/`Close()` teardown method."
